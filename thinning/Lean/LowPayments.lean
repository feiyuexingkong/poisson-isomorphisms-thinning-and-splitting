module

public import LowSources
public import RowPayments
public import TripleResources

@[expose] public section

/-!
# Using the mixed doublets and the joint triple draw without splitting whole orbits
-/
open MeasureTheory Set Filter IIDCloud
open scoped Classical
noncomputable section
namespace EquivariantThinning.Tori.Large
open TV Counts CircleRows Bands Rounding

variable {I : Type*} [Fintype I] {a b : ℝ} {m n r j k d t : ℕ}

local notation "M" => Fintype.card I

namespace Stock
variable (T : Tickets I k) (D : Draw I t d)
variable {x : ℝ}

lemma triples_payment (h : 0 ≤ a) (q : Request I) :
    Payment a (rowOf (labels q)) (need t d q * orbit M a 3) (triples D (rowOf (labels q))) := by
  let f (i : Fin (need t d q)) := rowOf (D.take ⟨q,i⟩).val
  have e : Function.Injective f := by
    intro i j v
    have s := D.inj (Subtype.ext (rowOf_inj v))
    exact eq_of_heq (Sigma.mk.inj s).2
  have m (i : Fin (need t d q)) : CircleRows.weight a (f i) = orbit M a 3 := rowOf_weight _
  have v (i : Fin (need t d q)) (j) :
      rowOf (labels q) j = 0 ∨ f i j = rowOf (labels q) j := by
    by_cases p : j ∈ labels q
    · exact Or.inr (by simp [f,rowOf,p,D.grows ⟨q,i⟩ p])
    exact Or.inl (by simp [rowOf,p])
  refine (Payment.whole h f e m v).widen ?_
  rintro _ ⟨i,rfl⟩
  exact ⟨⟨q,i⟩,rfl,rfl⟩

lemma mixed_payment (h : 0 ≤ a) (i : I) (l : x ∈ Icc 0 (orbit M a 2 / 2)) :
    Payment a (rowOf {i}) (k * orbit M a 2 + x) (doubles T (rowOf {i})) := by
  let f (u : Fin k) := T.row (i,some u)
  have m (u) : CircleRows.weight a (f u) = orbit M a 2 := rowOf_weight (T.pair i u)
  have v (u) (j) : rowOf {i} j = 0 ∨ f u j = rowOf {i} j := by
    by_cases p : j = i
    · subst j; simp [f,Tickets.row,rowOf,T.mem]
    simp [rowOf,p]
  have e : Function.Injective f := fun _ _ r => Option.some.inj (congrArg Prod.snd (T.injective r))
  have q := Payment.whole h f e m v
  have b : T.row (i,none) = duplicate (rowOf {i}) i := by simp [Tickets.row,twins]
  have s := Payment.cut (by simp [rowOf] : 0 < rowOf {i} i) b l.1
    (by rw [Tickets.row,same_weight]; exact l.2)
  have z : Disjoint (range f) {T.row (i,none)} := by
    apply disjoint_left.mpr
    rintro _ ⟨u,rfl⟩ t
    have r := T.injective (show T.row (i,some u) = T.row (i,none) from t)
    exact Option.some_ne_none _ (congrArg Prod.snd r)
  refine (q.add s z).widen ?_
  rintro _ (⟨u,rfl⟩|p)
  · exact ⟨_,_,rfl,rfl⟩
  exact ⟨i,none,rfl,p⟩

lemma pair_cut (s : Layer I 2) (l : x ∈ Icc 0 (orbit M a 3)) :
    Payment a (rowOf s.val) x (repeated (rowOf s.val)) := by
  obtain ⟨i,j,h,e⟩ := Finset.card_eq_two.mp (size s)
  have v (k : I) (q : k ∈ s.val) :
      Payment a (rowOf s.val) (x/2) {duplicate (rowOf s.val) k} := by
    apply Payment.cut (by simp [rowOf,q]) rfl (div_nonneg l.1 (by norm_num))
    rw [duplicate_weight,rowOf_len,size,rowOf_denom]
    norm_num [rowOf,q]
    exact div_le_div_of_nonneg_right l.2 (by norm_num)
  have u : i ∈ s.val := by simp [e]
  have p : j ∈ s.val := by simp [e]
  have d : Disjoint ({duplicate (rowOf s.val) i} : Set (I → ℕ)) {duplicate (rowOf s.val) j} := by
    apply Set.disjoint_singleton.mpr
    intro r
    have q : duplicate (rowOf s.val) i = duplicate (rowOf s.val) j := r
    have t := congrFun q i
    simp [duplicate,h] at t
  have g := (v i u).add (v j p) d
  rw [add_halves] at g
  refine g.widen fun z r => ⟨no_dup _,by rw [rowOf_len,size],?_⟩
  exact r.elim (fun q => ⟨i,by simp [rowOf,u],q⟩) (fun q => ⟨j,by simp [rowOf,p],q⟩)

end Stock

end EquivariantThinning.Tori.Large
