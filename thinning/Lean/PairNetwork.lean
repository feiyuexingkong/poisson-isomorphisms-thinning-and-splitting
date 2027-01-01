module

public import FlowCuts
public import TorusFamily

@[expose] public section

/-!
# The pair allocation and its finite objective

Two ordered copies of each mixed row are used. They have identical
permitted destinations. The total mass of their union is twice the
product of the two component probabilities. The diagonal has one copy.
-/
open Set Filter MeasureTheory
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Flow

variable {I : Type*} [Fintype I] {w q : I → ℝ}

lemma test_upper (w q f : I → ℝ) (a : ∀ i, 0 ≤ f i) (b : ∀ i, f i ≤ 1) :
    (∑ i, w i * f i) - (∑ i, q i * f i) ≤ tv w q := by
  let B := Finset.univ.filter fun i => q i < w i
  refine le_trans ?_ (le_worst (difference w q) B)
  rw [difference,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  unfold B
  rw [Finset.sum_filter]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← sub_mul]
  split
  · rename_i e
    exact mul_le_of_le_one_right (sub_nonneg.mpr e.le) (b i)
  · rename_i e
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_gt e)) (a i)

lemma test_abs (f : I → ℝ) (a : ∀ i, 0 ≤ f i) (b : ∀ i, f i ≤ 1)
    (h : ∑ i, w i = ∑ i, q i) :
    |(∑ i, w i * f i) - (∑ i, q i * f i)| ≤ tv w q := by
  refine abs_le.mpr ⟨?_,test_upper _ _ f a b⟩
  have l := test_upper w q (fun i => 1-f i)
    (fun i => sub_nonneg.mpr (b i)) (fun i => sub_le_self _ (a i))
  simp only [mul_sub,mul_one,Finset.sum_sub_distrib,h] at l
  linarith only [l]

end Flow
namespace Tori

abbrev Decisions (I : Type*) := I → I → Option I
abbrev Matrix (I : Type*) := I × I → Option I → ℝ

def incident {I : Type*} (i j : I) (z : Option I) : Prop :=
  z = none ∨ z = some i ∨ z = some j

namespace Family
open Flow
variable {I S : Type*} [Fintype I] [MeasurableSpace S]
variable (F : Family I S)

def Good (d : Decisions I) :=
  ∀ i j, F.edge i j → incident i j (d i j) ∧ d i j = d j i

def Allowed (d : Decisions I) (e : I × I) (z : Option I) :=
  if F.edge e.1 e.2 then z = d e.1 e.2 else incident e.1 e.2 z

def demand (t : ℝ) : Option I → ℝ
  | none => 1-t
  | some i => t * F.w i

def price (t : ℝ) (d : Decisions I) :=
  defect (Label.squareWeights F.w) (F.Allowed d) (F.demand t)

def costs (t : ℝ) := F.price t '' {d | F.Good d}

def minimum (t : ℝ) := sInf (F.costs t)

def Routed (d : Decisions I) (M : Matrix I) :=
  Allocation (Label.squareWeights F.w) (F.Allowed d) M

lemma demand_total (t : ℝ) : ∑ i, F.demand t i = 1 := by
  rw [Fintype.sum_option]
  simp only [demand,← Finset.mul_sum,F.total,mul_one,sub_add_cancel]

lemma supply_total : ∑ e, Label.squareWeights F.w e = 1 := by
  simpa only [tsum_fintype] using F.weights.product.total.tsum_eq

lemma allowed_nonempty (d : Decisions I) (e : I × I) : ∃ z, F.Allowed d e z := by
  by_cases h : F.edge e.1 e.2
  · exact ⟨d e.1 e.2,by simp [Allowed,h]⟩
  · exact ⟨none,by simp [Allowed,h,incident]⟩

lemma minimizing (t : ℝ) : IsLeast (F.costs t) (F.minimum t) := by
  have e : F.Good (fun _ _ => none) := fun _ _ _ => ⟨Or.inl rfl,rfl⟩
  have h : (F.costs t).Nonempty := ⟨_,_,e,rfl⟩
  have f : (F.costs t).Finite := (Set.toFinite _).image _
  obtain ⟨x,hx,b⟩ := f.isCompact.exists_isMinOn h continuousOn_id
  have m : IsLeast (F.costs t) x := ⟨hx,fun _ hu => b hu⟩
  rw [minimum,m.csInf_eq]
  exact m

lemma optimal_matrix (t : ℝ) (d : Decisions I) :
    ∃ M, F.Routed d M ∧ tv (load M) (F.demand t) = F.price t d :=
  (cut_formula F.weights.product.nonneg (F.allowed_nonempty d) (F.demand t)).1

variable {F} {d : Decisions I} {M : Matrix I}

lemma Good.endpoint (h : F.Good d) {e : I × I} {z : Option I}
    (p : F.Allowed d e z) : incident e.1 e.2 z := by
  unfold Allowed at p
  split at p
  · rename_i a
    rw [p]
    exact (h _ _ a).1
  · exact p

lemma Routed.bound (h : F.Routed d M) (i j : I) (z : Option I) :
    M (i,j) z ≤ F.w i * F.w j := Allocation.bound h _ _

lemma Routed.zero (h : F.Routed d M) (g : F.Good d) {i j k : I} (a : k ≠ i) (b : k ≠ j) :
    M (i,j) (some k) = 0 := by
  refine h.forbid _ _ (fun p => ?_)
  simpa [incident,a,b] using g.endpoint p

lemma Routed.hard (h : F.Routed d M) {i j : I} (p : F.edge i j) (z : Option I) :
    M (i,j) z = if z = d i j then F.w i * F.w j else 0 := by
  have no (k : Option I) (e : k ≠ d i j) : M (i,j) k = 0 :=
    h.forbid _ _ (by simp [Allowed,p,e])
  split
  · rename_i e
    subst z
    have r := h.row (i,j)
    rw [Finset.sum_eq_single (d i j) (fun k _ e => no k e) (by simp)] at r
    exact r
  · exact no z ‹_›

lemma Routed.load_total (h : F.Routed d M) : ∑ i, load M i = 1 :=
  (Allocation.total h).trans F.supply_total

end Family
end Tori
end EquivariantThinning
