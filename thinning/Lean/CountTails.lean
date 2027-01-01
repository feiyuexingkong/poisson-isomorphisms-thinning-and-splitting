module

public import RowWeights

@[expose] public section

/-!
# Summation of product rows by total count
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

open CircleRows TV Necessity Counts

lemma card_parts (C : Cloud S) : length (counts (F.parts C)) = C.card := by
  have t := F.count_merge (F.parts C) univ
  have p (i) : F.parts (F.parts C i) i = F.parts C i := by
    ext x
    simp [F.mem_parts]
  rw [F.merge_parts] at t
  simpa [count,p,Cloud.card,counts,length] using t.symm

variable [StandardBorelSpace S]

lemma position_size (i : I) (n : ℕ) : ∀ᵐ x ∂F.positions i n, x.card = n := by
  apply (ae_map_iff measurable_sample.aemeasurable
    (measurableSet_eq_fun measurable_card measurable_const)).mpr
  filter_upwards [ae_injective (F.comp i) n] with x hx
  exact card_sample hx

lemma conditional_counts (z : I → ℕ) : ∀ᵐ X ∂F.conditional z, counts X = z := by
  simp only [funext_iff,counts]
  exact ae_all_iff.mpr fun i => (measurePreserving_eval
    (fun j => F.positions j (z j)) i).quasiMeasurePreserving.ae (F.position_size _ _)

lemma counts_tail (w : F.EqualWeights) {a : ℝ} (ha : 0 ≤ a) (k : ℕ) :
    HasSum (large (I := I) k a) (tail (pois a) k) := by
  let B := {X : I → Cloud S | k ≤ length (counts X)}
  have mb : MeasurableSet B :=
    counts_meas (Set.to_countable {z | k ≤ length z}).measurableSet
  have h := F.product_sum ha mb
  have p := process_probability F.law (pois_law ha)
  have e : (Measure.pi (F.input a)).real B = tail (pois a) k := by
    have g : F.parts ⁻¹' B = (small S k)ᶜ := by
      ext C
      simp [B,F.card_parts,small]
    rw [← F.independent_parts ha,measureReal_def,Measure.map_apply F.parts_meas mb,g,
      ← measureReal_def,measureReal_compl (small_meas S k),probReal_univ,cdf _ (pois_law ha),tail]
  rw [e,weight_eq w] at h
  refine h.congr_fun fun z => ?_
  have t : B =ᵐ[F.conditional z] {_X | k ≤ length z} := by
    filter_upwards [F.conditional_counts z] with X hx
    simp [B,hx]
  rw [measureReal_congr t]
  by_cases l : k ≤ length z <;> simp [large,l,Measure.real]

end Family
end Tori
end EquivariantThinning
