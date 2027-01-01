module

public import RowRule

@[expose] public section

/-!
# The exact contributions of the designated sources and of the singleton channels
-/
open MeasureTheory Set Filter
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Tori
namespace Family
open Cube EquivariantThinning.Ordering IIDCloud

variable {I S : Type*} [Fintype I] [MeasurableSpace S]
variable (F : Family I S)

open TV Counts CircleRows Necessity Pair

variable [StandardBorelSpace S] {b : ℝ} {B : Set (Cloud S)}

def largeSet (B : Set (Cloud S)) := {C ∈ B | 2 ≤ C.card}
def oneSet (B : Set (Cloud S)) := {C ∈ B | C.card = 1}

omit [StandardBorelSpace S] in
lemma largeSet_meas (e : MeasurableSet B) : MeasurableSet (largeSet B) :=
  e.inter (measurable_card (Set.to_countable {n : ℕ | 2 ≤ n}).measurableSet)

omit [StandardBorelSpace S] in
lemma oneSet_meas (e : MeasurableSet B) : MeasurableSet (oneSet B) :=
  e.inter (measurableSet_eq_fun measurable_card measurable_const)

lemma high_sum (w : F.EqualWeights) (hb : 0 ≤ b) (hB : MeasurableSet B) :
    HasSum (F.high b B) ((process F.law (pois b)).real (largeSet B)) := by
  let A := {X : I → Cloud S | F.merge X ∈ B ∧ 2 ≤ length (counts X)}
  have m : MeasurableSet A := (hB.preimage F.merge_meas).inter
    (counts_meas (Set.to_countable {z | 2 ≤ length z}).measurableSet)
  have u : F.parts ⁻¹' A = largeSet B := by
    ext C
    simp [A,largeSet,F.merge_parts,F.card_parts]
  have e := F.product_sum hb m
  rw [← F.independent_parts hb,measureReal_def,Measure.map_apply F.parts_meas m,u,weight_eq w] at e
  rw [high,hasSum_extend_zero Rounding.reservation_injective]
  apply sum_many (f := fun z => CircleRows.weight b z * (F.conditional z).real (F.merge ⁻¹' B))
  refine e.congr_fun fun z => ?_
  by_cases k : 2 ≤ length z
  · have eq : A =ᵐ[F.conditional z] F.merge ⁻¹' B := by
      filter_upwards [F.conditional_counts z] with X h
      simp [A,h,k]
    rw [measureReal_congr eq,ite_eq_left k]
  · have eq : A =ᵐ[F.conditional z] (∅ : Set (I → Cloud S)) := by
      filter_upwards [F.conditional_counts z] with X h
      simp [A,h,k]
    rw [measureReal_congr eq,ite_eq_right k,measureReal_empty,mul_zero]

lemma low_sum (w : F.EqualWeights) (hb : 0 ≤ b) (hB : MeasurableSet B)
    {s : (I → ℕ) → I → ℝ} (p : ∀ i, HasSum (fun z => s z i) (pois b 1 / Fintype.card I)) :
    HasSum (fun z => F.earns (s z) B) ((process F.law (pois b)).real (oneSet B)) := by
  rw [process_support _ (pois_law hb) (oneSet_meas hB)
    (show ∀ C ∈ oneSet B, C.card = 1 from fun _ h => h.2),pointProb_one _ (oneSet_meas hB),
    show single ⁻¹' oneSet B = single ⁻¹' B by ext; simp [oneSet],
    F.law_real (hB.preimage measurable_single),Finset.mul_sum]
  apply hasSum_sum (f := fun i z => s z i * (F.comp i).real (single ⁻¹' B))
  intro i _
  rw [← mul_assoc,w i,mul_one_div]
  exact (p i).mul_right _

lemma target_total (hb : 0 ≤ b) (hB : MeasurableSet B) (no : ∅ ∉ B) :
    (process F.law (pois b)).real (largeSet B) + (process F.law (pois b)).real (oneSet B) =
      (process F.law (pois b)).real B := by
  have p := process_probability F.law (pois_law hb)
  have dis : Disjoint (largeSet B) (oneSet B) := disjoint_left.mpr fun C u v =>
    (by have := u.2; have := v.2; omega)
  have e : largeSet B ∪ oneSet B = B := by
    ext C
    constructor
    · exact fun h => h.elim And.left And.left
    · intro h
      have q : C.card ≠ 0 := by rintro g; exact no ((card_zero.mp g) ▸ h)
      by_cases r : C.card = 1
      · exact Or.inr ⟨h,r⟩
      exact Or.inl ⟨h,by omega⟩
  rw [← measureReal_union dis (oneSet_meas hB),e]

end Family
end Tori
end EquivariantThinning
