module

public import StarSemantics

@[expose] public section

/-!
# A faithful ordered binary representation of every rational star
-/
open DescriptiveComplexity FirstOrder
open scoped Classical
noncomputable section
namespace EquivariantThinning.Tori.BinaryStar.Presentation
open scoped EquivariantThinning.Tori.StarData

variable {K : Type} [Fintype K] {n : ℕ}

abbrev Rows (K : Type) (n : ℕ) := K ⊕ Option (Option (Option (Fin n)))

def item : Rows K n → Prop
  | .inl _ => True
  | .inr none => True
  | .inr (some (some (some _))) => True
  | _ => False

def tag : Rows K n → Prop
  | .inr none => True
  | .inr (some none) => True
  | _ => False

def mass (D : IntegerStar K) : Rows K n → ℕ
  | .inl i => D.b i
  | .inr none => D.a
  | .inr (some none) => D.c
  | .inr (some (some none)) => D.c
  | _ => 0

lemma rows_card : Fintype.card (Rows K n) = Fintype.card K + n + 3 := by
  simp only [Rows,Fintype.card_sum,Fintype.card_option,Fintype.card_fin]
  omega

lemma write_rows (D : IntegerStar K) (h : D.fits n) :
    letI := table (item (K := K) (n := n)) tag (mass D)
    IsLinOrd (BWLe (A := Rows K n)) ∧ Represents (Rows K n) D := by
  let := table (item (K := K) (n := n)) tag (mass D)
  have wt (i : Rows K n) : BWWeight i = mass D i := by
    apply table_weight
    rw [rows_card]
    refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show n ≤ Fintype.card K + n + 3 by omega))
    rcases i with i|(_|(_|(_|i)))
    · exact h.2.2.1 i
    · exact h.1
    · exact h.2.1
    · exact h.2.1
    · exact Nat.pow_pos (by decide)
  refine ⟨table_order _ _ _,?_,?_,?_,?_⟩
  · have z : {i : Rows K n | BWItem i ∧ BWTgt i} = {Sum.inr none} := by
      ext i
      change (item i ∧ tag i) ↔ i = _
      rcases i with _|(_|(_|(_|_))) <;> simp [item,tag]
    rw [centreMass,z,finsum_mem_singleton,wt]
    rfl
  · have z : {i : Rows K n | ¬BWItem i ∧ BWTgt i} = {Sum.inr (some none)} := by
      ext i
      change (¬item i ∧ tag i) ↔ i = _
      rcases i with _|(_|(_|(_|_))) <;> simp [item,tag]
    rw [torusMass,z,finsum_mem_singleton,wt]
    rfl
  · have z : {i : Rows K n | ¬BWItem i ∧ ¬BWTgt i} = {Sum.inr (some (some none))} := by
      ext i
      change (¬item i ∧ ¬tag i) ↔ i = _
      rcases i with _|(_|(_|(_|_))) <;> simp [item,tag]
    rw [copyMass,z,finsum_mem_singleton,wt]
    rfl
  · let f : K → PositiveLeaf (Rows K n) := fun i =>
      ⟨.inl i,trivial,fun e => e,by rw [wt]; exact D.hb i⟩
    have inj : Function.Injective f := fun _ _ z => Sum.inl.inj (congrArg Subtype.val z)
    have surj : Function.Surjective f := by
      rintro ⟨i,p,q,v⟩
      change item i at p
      change ¬ tag i at q
      rw [wt] at v
      rcases i with i|(_|(_|(_|i)))
      · exact ⟨i,Subtype.ext rfl⟩
      · exact (q trivial).elim
      · exact False.elim p
      · exact False.elim p
      · exact (Nat.lt_irrefl _ v).elim
    exact ⟨Equiv.ofBijective f ⟨inj,surj⟩,fun i => wt (.inl i)⟩

theorem binary_representation [Nonempty K] (D : StarData K) (e : D.Encoding)
    (hc : 1/3 ≤ D.c) (width : StarData.Idx K → ℕ) (p : ∀ i, e.den i < 2^width i) :
    ∃ (A : Type) (F : Fintype A) (B : Language.binWeights.Structure A),
      @Fintype.card A F = Fintype.card K + (∑ i, width i) + 4 ∧
      IsLinOrd (@BWLe A B) ∧ @Represents K A B e.integer ∧
      (@Ordinary A B (@Fintype.finite A F) ↔ Universal D.model.law D.model.G) := by
  let n := (∑ i, width i) + 1
  let A := Rows K n
  let := table (item (K := K) (n := n)) tag (mass e.integer)
  obtain ⟨o,r⟩ := write_rows e.integer (e.common_width width p)
  refine ⟨A,inferInstance,inferInstance,?_,o,r,?_⟩
  · change Fintype.card (Rows K n) = _
    rw [rows_card]
    unfold n
    omega
  · have h := r.truth (show 1/3 ≤ e.integer.data.c by rwa [e.data_integer])
    rwa [e.data_integer] at h

end EquivariantThinning.Tori.BinaryStar.Presentation
