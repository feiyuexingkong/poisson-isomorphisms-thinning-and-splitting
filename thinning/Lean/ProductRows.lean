module

public import IndependentParts

@[expose] public section

/-!
# Conditional independent iid positions at a fixed vector of counts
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
variable {a : ℝ}

def positions (i : I) (n : ℕ) : Measure (Cloud S) := (iid (F.comp i) n).map sample

def conditional (z : I → ℕ) := Measure.pi fun i => F.positions i (z i)

def counts (X : I → Cloud S) (i : I) := (X i).card

def rowProb (a : ℝ) (z : I → ℕ) := ∏ i, pois (a * F.w i) (z i)

omit [Fintype I] in
lemma counts_meas : Measurable (counts (I := I) (S := S)) :=
  Measurable.of_eval fun i => measurable_card.comp (measurable_pi_apply i)

lemma row_nonneg (ha : 0 ≤ a) (z : I → ℕ) : 0 ≤ F.rowProb a z :=
  Finset.prod_nonneg fun i _ => (pois_law (mul_nonneg ha (F.pos i).le)).nonneg _

variable [StandardBorelSpace S]

instance positions_prob (i : I) (n : ℕ) : IsProbabilityMeasure (F.positions i n) :=
  (Measure.isProbabilityMeasure_map_iff measurable_sample.aemeasurable).mpr inferInstance

instance conditional_prob (z : I → ℕ) : IsProbabilityMeasure (F.conditional z) := by
  unfold conditional
  infer_instance

lemma restrict_one (ha : 0 ≤ a) (i : I) (n : ℕ) :
    (F.input a i).restrict (Cloud.card ⁻¹' {n}) =
      ENNReal.ofReal (pois (a*F.w i) n) • F.positions i n := by
  ext B mB
  have p := (F.input_prob ha i)
  have m := mB.inter (measurable_card (measurableSet_singleton n))
  have c : ∀ x ∈ B ∩ Cloud.card ⁻¹' {n}, x.card = n := fun _ h => h.2
  have t := Necessity.process_support (F.comp i) (pois_law (mul_nonneg ha (F.pos i).le)) m c
  have e : sample (n := n) ⁻¹' (B ∩ Cloud.card ⁻¹' {n}) =ᵐ[iid (F.comp i) n] sample ⁻¹' B := by
    filter_upwards [ae_injective (F.comp i) n] with x hx
    simp [card_sample hx]
  change (F.input a i).real _ = _ at t
  rw [pointProb,measureReal_congr e] at t
  rw [Measure.restrict_apply mB,← ENNReal.ofReal_toReal (measure_ne_top (F.input a i) _)]
  rw [measureReal_def] at t
  rw [t,ENNReal.ofReal_mul ((pois_law (mul_nonneg ha (F.pos i).le)).nonneg _),measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _),smul_apply,smul_eq_mul,positions,
    Measure.map_apply measurable_sample mB]

theorem restrict_vector (ha : 0 ≤ a) (z : I → ℕ) :
    (Measure.pi (F.input a)).restrict ((counts (S := S)) ⁻¹' {z}) =
      ENNReal.ofReal (F.rowProb a z) • F.conditional z := by
  have p := F.input_prob ha
  have e : counts (S := S) ⁻¹' {z} = univ.pi (fun i => Cloud.card ⁻¹' {z i}) := by
    ext x
    simp [counts,funext_iff]
  rw [e,Measure.restrict_pi_pi]
  apply Measure.pi_eq
  intro B _
  have t (s : Finset I) :
      ENNReal.ofReal (∏ i ∈ s, pois (a * F.w i) (z i)) =
        ∏ i ∈ s, ENNReal.ofReal (pois (a * F.w i) (z i)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi,Finset.prod_insert hi,
        ENNReal.ofReal_mul ((pois_law (mul_nonneg ha (F.pos i).le)).nonneg _),ih]
  rw [smul_apply,smul_eq_mul,conditional,Measure.pi_pi,rowProb,t]
  simp only [F.restrict_one ha,smul_apply,smul_eq_mul,Finset.prod_mul_distrib]

end Family
end Tori
end EquivariantThinning
