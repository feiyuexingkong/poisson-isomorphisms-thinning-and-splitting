module

public import PoissonCounts

@[expose] public section

/-!
# Intensity via expectations of counts

Intensity imposes no distributional restriction on a thinning beyond
its first moments. We recover it for Poisson laws from the count formula.
-/

open MeasureTheory Set Filter Function TopologicalSpace
open FinitePoissonSplitting
open scoped ENNReal Topology

noncomputable section
namespace PoissonGroups
namespace Config

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S] {η : Measure S}
  {μ : Measure (Config S)} {a : ℝ}

def Intensity (η : Measure S) (a : ℝ) (μ : Measure (Config S)) : Prop :=
  ∀ D : Set S, MeasurableSet D → bounded D →
    (∫⁻ X, (count D X : ℝ≥0∞) ∂μ) = ENNReal.ofReal (a * η.real D)

lemma weighted (r : ℝ) :
    HasSum (fun n : ℕ => (n:ℝ) * (Real.exp (-r) * expTerm r n)) r := by
  let f (n : ℕ) := (n:ℝ) * (Real.exp (-r) * expTerm r n)
  have h : HasSum (fun n => f (n+1)) r := by
    have e (n) : f (n+1) = r * (Real.exp (-r) * expTerm r n) := by
      unfold f
      push_cast
      rw [mul_left_comm,expTerm_succ,mul_left_comm]
    simp_rw [e]
    simpa only [mul_one] using (process_weights r).mul_left r
  change HasSum f r
  rw [← hasSum_nat_add_iff' 1]
  simpa [f] using h

variable [SecondCountableTopology S] [T1Space S] [BorelSpace S] [StandardBorelSpace S]
  [IsFiniteMeasureOnCompacts η] [NullSingletonClass η]

theorem Poisson.intensity (hm : Poisson η a μ) (ha : 0 ≤ a) : Intensity η a μ := by
  intro D hd bd
  let r := a * η.real D
  have hr : 0 ≤ r := mul_nonneg ha measureReal_nonneg
  have ht : Measurable (fun k : ℕ => (k:ℝ≥0∞)) := measurable_of_countable _
  rw [← lintegral_map ht (measurable_count hd bd),lintegral_countable']
  simp_rw [Measure.map_apply (measurable_count hd bd) (measurableSet_singleton _),
    hm.count_law ha D hd bd]
  have pos (k : ℕ) : 0 ≤ (k:ℝ) * (Real.exp (-r) * expTerm r k) :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Real.exp_pos _).le (expTerm_nonneg hr k))
  have h := ENNReal.ofReal_tsum_of_nonneg pos (weighted r).summable
  rw [(weighted r).tsum_eq] at h
  simp_rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast] at h
  exact h.symm

end Config
end PoissonGroups
