module

public import ProductRows

@[expose] public section

/-!
# The probability mixture over integer vectors of component counts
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

open scoped ENNReal

variable [StandardBorelSpace S] {a : ℝ}

theorem product_sum (ha : 0 ≤ a) {B : Set (I → Cloud S)} (m : MeasurableSet B) :
    HasSum (fun z => F.rowProb a z * (F.conditional z).real B)
      ((Measure.pi (F.input a)).real B) := by
  have p := F.input_prob ha
  let L := fun z : I → ℕ => B ∩ counts ⁻¹' {z}
  have l (z) : MeasurableSet (L z) :=
    m.inter (counts_meas (measurableSet_singleton _))
  have d : Pairwise (Function.onFun Disjoint L) :=
    fun _ _ n => disjoint_left.mpr fun _ h h' => n (h.2.symm.trans h'.2)
  have t : (⋃ z, L z) = B := by ext; simp [L]
  let μ := Measure.pi (F.input a)
  have s : (∑' z, μ (L z)) = μ B := by rw [← measure_iUnion d l,t]
  have k := ENNReal.summable_toReal (show (∑' z, μ (L z)) ≠ ∞ by rw [s]; exact measure_ne_top _ _)
  change HasSum _ (μ B).toReal
  rw [← s,ENNReal.tsum_toReal_eq (fun z => measure_ne_top _ _)]
  refine k.hasSum.congr_fun fun z => ?_
  symm
  change ((Measure.pi (F.input a)) (B ∩ counts ⁻¹' {z})).toReal = _
  rw [← Measure.restrict_apply m,F.restrict_vector ha,smul_apply,smul_eq_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (F.row_nonneg ha _),measureReal_def]

theorem row_weights (ha : 0 ≤ a) : Label.Weights (F.rowProb a) := by
  have p := F.input_prob ha
  exact ⟨F.row_nonneg ha,by simpa [Measure.real] using F.product_sum ha MeasurableSet.univ⟩

theorem process_rows (ha : 0 ≤ a) {B : Set (Cloud S)} (m : MeasurableSet B) :
    HasSum (fun z => F.rowProb a z * (F.conditional z).real (F.merge ⁻¹' B))
      ((process F.law (pois a)).real B) := by
  have t := F.product_sum ha (m.preimage F.merge_meas)
  have e : F.parts ⁻¹' (F.merge ⁻¹' B) = B := by ext; simp [F.merge_parts]
  have q : (Measure.pi (F.input a)).real (F.merge ⁻¹' B) = (process F.law (pois a)).real B := by
    rw [← F.independent_parts ha,measureReal_def,Measure.map_apply F.parts_meas
      (m.preimage F.merge_meas),e,measureReal_def]
  rwa [q] at t

end Family
end Tori
end EquivariantThinning
