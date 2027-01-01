module

public import PeriodWindow

@[expose] public section

/-! # Rescaled coordinates on rays -/
open MeasureTheory Set Filter Function Real
open scoped Topology
noncomputable section
namespace FinitePoissonSplitting
namespace Oscillation


def ray (θ : ℝ) := {x : ℝ | 0 < x ∧ Feasible x (θ*x)}
def step (t θ : ℝ) := √(t*θ)
def multiplier (t b : ℝ) := √b/√t
def endpoint (t θ u : ℝ) := t/θ-u/step t θ
def rescale (t θ x : ℝ) := (t/θ-x)*step t θ

variable {t θ x u v : ℝ}

lemma step_pos (pt : 0 < t) (pθ : 0 < θ) : 0 < step t θ :=
  Real.sqrt_pos.mpr (mul_pos pt pθ)

lemma step_zero (t : ℝ) : Tendsto (step t) (𝓝[>] 0) (𝓝 0) := by
  have e : ContinuousAt (step t) 0 := by unfold step;fun_prop
  simpa [step] using (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0:ℝ)) e.tendsto)

lemma multiplier_one (pt : 0 < t) : multiplier t t = 1 :=
  div_self (Real.sqrt_pos.mpr pt).ne'

lemma rescale_eq (pt : 0 < t) (pθ : 0 < θ) (x : ℝ) :
    rescale t θ x * multiplier t (θ*x) = (t-θ*x)*√x := by
  have ps := Real.sqrt_pos.mpr pt
  unfold rescale multiplier step
  rw [sqrt_mul pt.le,sqrt_mul pθ.le]
  field_simp
  ring_nf
  rw [Real.sq_sqrt pθ.le]
  ring

lemma endpoint_mul (pt : 0 < t) (pθ : 0 < θ) (u : ℝ) :
    θ * endpoint t θ u = t - u * step t θ / t := by
  have ps := step_pos pt pθ
  unfold endpoint
  rw [mul_sub,mul_div_cancel₀ _ pθ.ne']
  congr 1
  field_simp
  rw [show step t θ ^ 2 = t*θ from Real.sq_sqrt (mul_pos pt pθ).le]
  ring

lemma endpoint_order (pt : 0 < t) (pθ : 0 < θ) (h : u ≤ v) :
    endpoint t θ v ≤ endpoint t θ u := by
  unfold endpoint
  gcongr
  exact (step_pos pt pθ).le

lemma rescale_le (pt : 0 < t) (pθ : 0 < θ) (h : endpoint t θ u ≤ x) :
    rescale t θ x ≤ u := by
  rw [rescale,← le_div_iff₀ (step_pos pt pθ)]
  unfold endpoint at h
  linarith

lemma le_rescale (pt : 0 < t) (pθ : 0 < θ) (h : x ≤ endpoint t θ u) :
    u ≤ rescale t θ x := by
  rw [rescale,← div_le_iff₀ (step_pos pt pθ)]
  unfold endpoint at h
  linarith

lemma endpoint_width (pt : 0 < t) (pθ : 0 < θ) (u v : ℝ) :
    (endpoint t θ u - endpoint t θ v) * step t θ = v-u := by
  have q := step_pos pt pθ
  unfold endpoint
  field_simp
  ring

end Oscillation
end FinitePoissonSplitting
