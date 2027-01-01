module

public import Moments

@[expose] public section

/-!
# Recovery of a density from Poisson counts

The count variables need not be independent or nested. This is useful
for ancestors with a random geometry after conditioning on the geometry.
-/
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped NNReal ENNReal Topology

noncomputable section
namespace UniversalPoisson

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Square-integrable errors whose integrated squares are summable
converge almost surely to zero. -/
theorem summable_error {Y : ℕ → Ω → ℝ} (m : ∀ k, Measurable (Y k))
    {e : ℕ → ℝ} (en : ∀ k, 0 ≤ e k)
    (sq : ∀ k, (∫⁻ x, ENNReal.ofReal ((Y k x)^2) ∂μ) = ENNReal.ofReal (e k))
    (he : Summable e) :
    ∀ᵐ x ∂μ, Tendsto (fun k => Y k x) atTop (𝓝 0) := by
  let g (k : ℕ) (x : Ω) := ENNReal.ofReal ((Y k x)^2)
  have mg (k : ℕ) : Measurable (g k) := ((m k).pow_const _).ennreal_ofReal
  have ht : (∫⁻ x, ∑' k, g k x ∂μ) ≠ ∞ := by
    rw [lintegral_tsum (fun k => (mg k).aemeasurable)]
    simp_rw [g, sq]
    rw [← ENNReal.ofReal_tsum_of_nonneg en he]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top (Measurable.tsum mg) ht] with x hx
  have hn := (ENNReal.summable_toReal hx.ne).tendsto_atTop_zero
  have hs : Tendsto (fun k => (Y k x)^2) atTop (𝓝 0) := by
    simpa only [g,ENNReal.toReal_ofReal (sq_nonneg _)] using hn
  rw [tendsto_zero_iff_abs_tendsto_zero]
  simpa only [Function.comp_def,Real.sqrt_sq_eq_abs,Real.sqrt_zero] using hs.sqrt

/-- Only the marginal Poisson laws and the growth of the observation
volumes enter here. -/
theorem density_limit {r : ℝ≥0} {v : ℕ → ℝ≥0} {N : ℕ → Ω → ℕ}
    (m : ∀ k, Measurable (N k))
    (law : ∀ k, μ.map (N k) = poissonMeasure (r*v k))
    (hp : ∀ k, 0 < v k) (hv : Summable fun k => ((v k:ℝ))⁻¹) :
    ∀ᵐ x ∂μ, Tendsto (fun k => (N k x:ℝ)/v k) atTop (𝓝 (r:ℝ)) := by
  let Y (k : ℕ) (x : Ω) := (N k x:ℝ)/v k-(r:ℝ)
  have my (k : ℕ) : Measurable (Y k) :=
    (measurable_of_countable (fun n : ℕ => (n:ℝ)/v k-(r:ℝ))).comp (m k)
  have he : Summable (fun k => (r:ℝ)/v k) := by
    simpa only [div_eq_mul_inv] using hv.mul_left (r:ℝ)
  have hs (k : ℕ) :
      (∫⁻ x, ENNReal.ofReal ((Y k x)^2) ∂μ) = ENNReal.ofReal ((r:ℝ)/v k) := by
    have hg : Measurable (fun n : ℕ => ENNReal.ofReal (((n:ℝ)/v k-r)^2)) :=
      measurable_of_countable _
    rw [← Moments.lintegral_scaled_square r (v k) (hp k), ← law k,lintegral_map hg (m k)]
  filter_upwards [summable_error my (fun _ => by positivity) hs he] with x hx
  exact tendsto_sub_nhds_zero_iff.mp hx

theorem geometric_growth {v : ℕ → ℝ≥0} (hg : ∀ k, (2:ℝ)^k ≤ (v k:ℝ)) :
    (∀ k, 0 < v k) ∧ Summable (fun k => (v k:ℝ)⁻¹) := by
  have hp (k : ℕ) : (0:ℝ) < v k := lt_of_lt_of_le (by positivity) (hg k)
  refine ⟨fun k => hp k, Summable.of_nonneg_of_le (fun k => inv_nonneg.mpr (hp k).le) ?_
    (summable_geometric_of_lt_one (r := (2:ℝ)⁻¹) (by norm_num) (by norm_num))⟩
  intro k
  rw [inv_pow, ← one_div, ← one_div]
  exact one_div_le_one_div_of_le (by positivity) (hg k)

end UniversalPoisson
