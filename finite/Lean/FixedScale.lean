module

public import PeriodWindow

@[expose] public section

/-! # Location and initial segment of the fixed-rate window -/
open MeasureTheory Set Filter Function Real
open scoped Topology
noncomputable section
namespace FinitePoissonSplitting
namespace Oscillation


def fixed (t A δ : ℝ) := {x : ℝ | A ≤ x ∧ Feasible x (t-δ)}
def bound (δ u : ℝ) := u^2/δ^2

variable {t δ x u v A : ℝ}

lemma bound_pos (d : 0 < δ) (l : 0 < u) : 0 < bound δ u := by
  unfold bound
  positivity

lemma bound_order (d : 0 < δ) (l : 0 < u) (uv : u ≤ v) : bound δ u ≤ bound δ v := by
  unfold bound
  gcongr

lemma bound_width (d : 0 < δ) (u v : ℝ) :
    (bound δ v - bound δ u) * δ^2 = v^2-u^2 := by
  unfold bound
  rw [← sub_div,div_mul_cancel₀ _ (by positivity)]

lemma scaled_at (d : 0 < δ) (l : 0 < u) : δ*√(bound δ u) = u := by
  rw [bound,sqrt_div (sq_nonneg u),Real.sqrt_sq l.le,Real.sqrt_sq d.le,mul_div_cancel₀ _ d.ne']

lemma le_scaled (d : 0 < δ) (l : 0 < u) (h : bound δ u ≤ x) : u ≤ δ*√x :=
  (scaled_at d l).symm.le.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) d.le)

lemma scaled_le (d : 0 < δ) (l : 0 < u) (h : x ≤ bound δ u) : δ*√x ≤ u :=
  (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) d.le).trans (scaled_at d l).le

lemma bound_large (l : 0 < u) (A : ℝ) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, A ≤ bound δ u := by
  have q : ∀ᶠ δ : ℝ in 𝓝 0, A*δ^2 < u^2 :=
    ContinuousAt.eventually_lt (f := fun δ => A*δ^2) (g := fun _ => u^2)
      (by fun_prop) continuousAt_const (by simpa using sq_pos_of_pos l)
  filter_upwards [eventually_mem_nhdsWithin,q.filter_mono nhdsWithin_le_nhds] with δ d e
  change 0 < δ at d
  exact (le_div_iff₀ (by positivity : 0 < δ^2)).mpr e.le

lemma initial (p : ThresholdRoot t) :
    ∃ A₀ : ℝ, 1000000000 ≤ A₀ ∧
      ∀ A ≥ A₀, ∀ M : ℝ, ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ x ∈ Icc A M, Feasible x (t-δ) := by
  obtain ⟨u,v,w,z,b⟩ := exists_bands p
  obtain ⟨β,η,A₀,h⟩ := b.uniform p (f := fun _ => 1) continuousAt_const rfl
  refine ⟨A₀,h.init,?_⟩
  intro A ha M
  have e : ∀ᶠ δ : ℝ in 𝓝 0, δ*√M < u :=
    ContinuousAt.eventually_lt (f := fun δ => δ*√M) (g := fun _ => u)
      (by fun_prop) continuousAt_const (by simpa using b.pos)
  filter_upwards [eventually_mem_nhdsWithin,e.filter_mono nhdsWithin_le_nhds,
    (gt_mem_nhds h.radius : ∀ᶠ δ in 𝓝 (0:ℝ), δ < η).filter_mono nhdsWithin_le_nhds] with δ d q r
  change 0 < δ at d
  intro x hx
  have y : t-δ ∈ Icc (t-η) t := ⟨by linarith,by linarith⟩
  exact (h.test x (ha.trans hx.1) _ y (δ*√x) (by ring)).below
    ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hx.2) d.le).trans q.le)

end Oscillation
end FinitePoissonSplitting
