module

public import CriticalPlan
public import AwayResult
public import ThresholdNecessary
public import ThresholdSign

@[expose] public section

/-! # An exact criterion for all sufficiently large inputs -/
open MeasureTheory Set Filter Function Real PoissonGroups
open scoped Topology
noncomputable section
namespace FinitePoissonSplitting
open Closing


variable {a b t : ℝ}

lemma ThresholdRoot.small_right (p : ThresholdRoot t) :
    ∃ c, t < c ∧ c ≤ 129/100 ∧ thresholdFn c ≤ 1/1000000 := by
  obtain ⟨δ,d,w⟩ := Metric.continuousAt_iff.mp (thresholdFn_deriv t).continuousAt
    (1/1000000) (by norm_num)
  obtain ⟨c,l,r⟩ := exists_between (lt_min p.bounds.2 (show t < t+δ by linarith))
  have e := w (x := c) (by rw [Real.dist_eq,abs_of_pos (sub_pos.mpr l)];linarith [(lt_min_iff.mp r).2])
  rw [Real.dist_eq,p.zero,sub_zero] at e
  exact ⟨c,l,(lt_min_iff.mp r).1.le,(le_abs_self _).trans e.le⟩

variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] (ν : Measure S)
    [IsProbabilityMeasure ν] [NullSingletonClass ν]

theorem critical_sufficient (ha : 10^60 ≤ a) (la : exp 4000000 ≤ a)
    (hl : 1289/1000 ≤ b) (hu : b ≤ 129/100) (hb : thresholdFn b ≤ 1/1000000)
    (v : 0 ≤ V a b) : Admits ν a b := by
  have h : Band a b (cutoff a b) := ⟨ha,hl,hu,rfl⟩
  obtain ⟨R,M,d⟩ := h.get_data la
  have e := V_upper h.pa h.pb (by linarith) (d := 10^8) (by norm_num)
    (by push_cast;linarith)
  norm_num at e
  have f : Ready a b (cutoff a b) R M := ⟨d,v,by linarith [Closing.exp_one]⟩
  exact f.realize ν

theorem sufficient_eventually (p : ThresholdRoot t) :
    ∀ᶠ a : ℝ in atTop, ∀ b : ℝ, 0 < b → b ≤ a → 0 ≤ V a b → Admits ν a b := by
  obtain ⟨c,l,r,hc⟩ := p.small_right
  obtain ⟨u,_,w⟩ := p.exclude (ε := t-1289/1000) (by linarith [p.bounds.1])
  filter_upwards [Completion.uniform_above ν p l,eventually_ge_atTop u,
    eventually_ge_atTop ((10:ℝ)^60),eventually_ge_atTop (exp 4000000)] with a s y ha la
  intro b hb ba v
  rcases le_or_gt c b with q|q
  · exact s b q ba
  have low : 1289/1000 ≤ b :=
    le_of_not_gt fun e => (w a y b hb (by linarith)).not_ge v
  exact critical_sufficient ν ha la low (q.le.trans r)
    ((thresholdFn_strictMono.monotone q.le).trans hc) v

theorem limit_iff :
    ∃ A : ℝ, 0 < A ∧ ∀ a ≥ A, ∀ b : ℝ, 0 < b → b ≤ a →
      (Admits ν a b ↔ 0 ≤ V a b) := by
  obtain ⟨t,p,_⟩ := exists_threshold
  obtain ⟨A,w⟩ := eventually_atTop.mp (sufficient_eventually ν p)
  refine ⟨max 1 A,zero_lt_one.trans_le (le_max_left ..),?_⟩
  intro a ha b hb l
  refine ⟨?_,w a ((le_max_right ..).trans ha) b hb l⟩
  intro u
  obtain ⟨F,G,_,s⟩ := u.split ν
  have := process_probability ν (add_pos s.ma s.mb).le
  exact s.V_nonneg

theorem ThresholdRoot.full_range (p : ThresholdRoot t) :
    ∃ A : ℝ, 0 < A ∧ ∀ a ≥ A, ∀ b ∈ Icc t a, Admits ν a b := by
  obtain ⟨A,q,w⟩ := limit_iff ν
  refine ⟨max A 40000,q.trans_le (le_max_left ..),?_⟩
  intro a ha b hb
  exact (w a ((le_max_left ..).trans ha) b (p.pos.trans_le hb.1) hb.2).mpr
    (p.criterion_positive ((le_max_right ..).trans ha) hb.1).le

theorem ThresholdRoot.below_limit (p : ThresholdRoot t) (ε : ℝ) (he : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ a ≥ A, ∀ b : ℝ, 0 < b → b ≤ t-ε → ¬Admits ν a b := by
  obtain ⟨A,q,w⟩ := p.exclude he
  refine ⟨A,q,?_⟩
  intro a ha b hb u f
  obtain ⟨F,G,_,s⟩ := f.split ν
  have := process_probability ν (add_pos s.ma s.mb).le
  exact (w a ha b hb u).not_ge s.V_nonneg

theorem limit_theorem :
    (∃ A : ℝ, 0 < A ∧ ∀ a ≥ A, ∀ b : ℝ, 0 < b → b ≤ a →
      (Feasible a b ↔ 0 ≤ V a b)) ∧
    (∀ a b, 0 < a → 0 < b → ∃ m, ∀ i ∉ Finset.range m, deficit a b i = 0) ∧
    ∃ t, ThresholdRoot t ∧ (∀ u, ThresholdRoot u → u = t) ∧
      (∃ A : ℝ, 0 < A ∧ ∀ a ≥ A, ∀ b ∈ Icc t a, Feasible a b) ∧
      (∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 0 < A ∧ ∀ a ≥ A,
        ∀ b : ℝ, 0 < b → b ≤ t-ε → ¬Feasible a b) := by
  obtain ⟨t,p,_⟩ := exists_threshold
  exact ⟨limit_iff uniformInterval,fun _ _ => deficit_finite,t,p,
    fun _ u => u.unique p,p.full_range uniformInterval,p.below_limit uniformInterval⟩

end FinitePoissonSplitting
