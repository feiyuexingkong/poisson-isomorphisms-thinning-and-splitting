module

public import PoissonIterate

@[expose] public section

/-! # Poisson generating functional of the iid exponential arrivals -/
open MeasureTheory Set Filter Function
open scoped ENNReal Topology
noncomputable section
namespace RenewalSymmetry.Poisson

open Hazard


variable {g : ℝ → ℝ} {a T : ℝ}

lemma weighted_limit (ha : 0 < a) (hT : 0 ≤ T) (hg : ∀ t, g t ∈ Icc 0 1)
    (tg : ∀ t, T < t → g t = 1) :
    ∀ᵐ x ∂waits (exponential a),
      Tendsto (fun n => weighted a T g n 0 x) atTop (𝓝 (pg g x)) := by
  filter_upwards [escape ha hT] with x hx
  apply (product_limit hg x).congr'
  filter_upwards [hx] with n hn
  simp only [weighted,zero_add,future_tail tg hn.le a,mul_one]

/-- Arrivals are the successive nonempty partial sums of a one-sided
sequence of independent exponential waits. Their probability generating
functional is the Poisson one for every measurable [0,1]-valued test equal
to one beyond a finite nonnegative horizon. -/
theorem pgfl (ha : 0 < a) (hT : 0 ≤ T) (mg : Measurable g)
    (hg : ∀ t, g t ∈ Icc 0 1) (tg : ∀ t, T < t → g t = 1) :
    (∫ x, pg g x ∂Measure.infinitePi (fun _ : ℕ => exponential a)) =
      Real.exp (-a * ∫ t in Icc 0 T, 1-g t) := by
  let := exponential_probability ha
  have lim : Tendsto (fun n => ∫ x, weighted a T g n 0 x ∂waits (exponential a))
      atTop (𝓝 (∫ x, pg g x ∂waits (exponential a))) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => 1)
    · exact fun n => ((weighted_meas ha mg hg T n).comp measurable_prodMk_left).aestronglyMeasurable
    · exact integrable_const _
    · intro n
      apply Eventually.of_forall
      intro x
      rw [Real.norm_eq_abs,abs_of_nonneg (weighted_bounds ha hg tg n 0 x).1]
      exact (weighted_bounds ha hg tg n 0 x).2
    exact weighted_limit ha hT hg tg
  have seq : Tendsto (fun n => ∫ x, weighted a T g n 0 x ∂waits (exponential a))
      atTop (𝓝 (future a T g 0)) :=
    tendsto_const_nhds.congr' (Eventually.of_forall fun n =>
      (weighted_expectation ha hT mg hg tg n le_rfl).symm)
  refine (tendsto_nhds_unique lim seq).trans ?_
  rw [future,intervalIntegral.integral_of_le hT,integral_Icc_eq_integral_Ioc]

end RenewalSymmetry.Poisson
