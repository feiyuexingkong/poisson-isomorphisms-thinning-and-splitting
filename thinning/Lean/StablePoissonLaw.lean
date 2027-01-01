module

public import FiniteDecisionsLimit

@[expose] public section

/-!
# Continuity of the pushforward law at an almost surely stable sequence of maps
-/
open MeasureTheory Set Filter IIDCloud
open scoped Classical ENNReal Topology symmDiff
noncomputable section
namespace EquivariantThinning.Retention

open Counts

variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
  {G : Set (S ≃ᵐ S)} {T : ℕ → Cloud S → Cloud S} {C : Cloud S}
  {ν : Measure S} [IsProbabilityMeasure ν] {a b : ℝ} {u : ℕ → ℝ}

lemma event_limit {μ : Measure (Cloud S)} [IsFiniteMeasure μ]
    (t : ∀ n, Measurable (T n)) (s : ∀ᵐ C ∂μ, ∀ᶠ n in atTop, settle T C = T n C)
    {B : Set (Cloud S)} (m : MeasurableSet B) :
    Tendsto (fun n => (μ.map (T n)).real B) atTop (𝓝 ((μ.map (settle T)).real B)) := by
  let f := fun (F : Cloud S → Cloud S) => (F ⁻¹' B).indicator (fun _ => (1:ℝ))
  have e {F : Cloud S → Cloud S} (h : Measurable F) :
      (μ.map F).real B = ∫ C, f F C ∂μ := by
    rw [measureReal_def,Measure.map_apply h m]
    exact (integral_indicator_one (h m)).symm
  simp only [fun n => e (t n),e (settle_meas t)]
  apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
    (fun n => ((measurable_const.indicator (t n m))).aestronglyMeasurable)
    (integrable_const _)
  · intro n
    filter_upwards with C
    by_cases p : C ∈ T n ⁻¹' B <;> simp [p]
  · filter_upwards [s] with C p
    apply tendsto_const_nhds.congr'
    filter_upwards [p] with n hn
    simp only [f,indicator,mem_preimage,hn]

theorem settle_law (ha : 0 ≤ a) (hb : 0 ≤ b)
    (t : ∀ n, Thinning G (T n))
    (s : ∀ᵐ C ∂process ν (pois a), ∀ᶠ n in atTop, settle T C = T n C)
    (p : ∀ n, 0 ≤ u n)
    (e : ∀ n, (process ν (pois a)).map (T n) = process ν (pois (u n)))
    (l : ∀ n, dist b (u n) < radius n) :
    (process ν (pois a)).map (settle T) = process ν (pois b) := by
  have pa := process_probability ν (pois_law ha)
  have pb := process_probability ν (pois_law hb)
  ext B m
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  have h := event_limit (fun n => (t n).meas) s m
  refine tendsto_nhds_unique h ?_
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ radius_zero
  filter_upwards with n
  have pn := process_probability ν (pois_law (p n))
  have q := l n
  rw [dist_comm,Real.dist_eq] at q
  rw [e n,Real.dist_eq]
  exact (TV.abs_le_dist m).trans ((TV.process_lipschitz ν (p n) hb).trans q.le)

end EquivariantThinning.Retention
