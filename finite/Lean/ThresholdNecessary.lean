module

public import ThresholdBase
public import PoissonMedian
public import EqualBoundary

@[expose] public section

/-!
# Uniform exclusion below the critical threshold

For the subcritical implication of Theorem 1.1 the central limit theorem
can be avoided. Pair the atoms for the lower median inequality, then use
a window bound for just the two atoms at the cutoff.
-/
open MeasureTheory Real Filter
noncomputable section
namespace FinitePoissonSplitting

variable {a b t : ℝ}

/-- A finite-parameter upper bound for D, valid all the way down to b = 0
from the right. -/
theorem D_upper (ha : 0 < a) (hb : 0 < b) (hs : b ≤ 2) :
    D a b ≤ thresholdFn b + 2 * mass (a+b) (cutoff a b) +
      mass (a+b) (cutoff a b+1) := by
  let k := cutoff a b
  have h := poissonTail_half (add_pos ha hb) (cutoff_bounds ha hb).2
  have w := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hs)
  have e := (excess_bounds k ha.le hb).2
  change excess (a+b) k - excess a k - poissonTail (a+b) (k+1) -
    poissonTail (a+b) (k+2) + b * exp (-b) ≤
      thresholdFn b + 2 * mass (a+b) k + mass (a+b) (k+1)
  unfold thresholdFn
  change (2-b)*(1/2) ≤ (2-b)*poissonTail (a+b) k at w
  linarith [poissonTail_succ (a+b) k, poissonTail_succ (a+b) (k+1)]

/-- A uniform error bound with a user-chosen positive integer d. -/
theorem V_upper (ha : 0 < a) (hb : 0 < b) (hs : b ≤ 2)
    {d : ℕ} (hd : 0 < (d:ℝ)) (ha' : (d:ℝ)^2 + 1 ≤ a) :
    V a b < thresholdFn b + 3 * (exp 1 / d) := by
  have hk : (d:ℝ)^2 ≤ cutoff a b := by linarith [(cutoff_bounds ha hb).1]
  have ht : (d:ℝ)^2 ≤ ((cutoff a b+1 : ℕ):ℝ) := by push_cast; linarith
  refine (V_lt_D ha hb).trans_le ((D_upper ha hb hs).trans ?_)
  linarith [mass_uniform_bound (add_pos ha hb) hd hk, mass_uniform_bound (add_pos ha hb) hd ht]

theorem ThresholdRoot.exclude (p : ThresholdRoot t) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ a ≥ A, ∀ b : ℝ, 0 < b → b ≤ t - ε → V a b < 0 := by
  have h : thresholdFn (t-ε) < 0 := by
    rw [← p.zero]
    exact thresholdFn_strictMono (by linarith)
  obtain ⟨d,hd⟩ := exists_nat_gt (3 * exp 1 / -thresholdFn (t-ε))
  have d0 : 0 < (d:ℝ) := (div_pos (by positivity) (neg_pos.mpr h)).trans hd
  have ed := (div_lt_iff₀ (neg_pos.mpr h)).mp hd
  have r : 3 * (exp 1 / d) < -thresholdFn (t-ε) := by
    rw [← mul_div_assoc, div_lt_iff₀ d0, mul_comm _ (d:ℝ)]
    exact ed
  refine ⟨(d:ℝ)^2 + 1, by positivity, fun a ha b hb ht => ?_⟩
  refine (V_upper (by linarith [sq_nonneg (d:ℝ)]) hb (by linarith [p.bounds.2]) d0 ha).trans ?_
  linarith [thresholdFn_strictMono.monotone ht]

theorem uniform_subcritical :
    ∃ t, ThresholdRoot t ∧ (∀ s, ThresholdRoot s → s = t) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ a : ℝ in atTop, ∀ b : ℝ, 0 < b → b ≤ t - ε → V a b < 0 := by
  obtain ⟨t,p,_⟩ := exists_threshold
  refine ⟨t,p,fun s q => q.unique p, fun _ hε => ?_⟩
  obtain ⟨A,_,w⟩ := p.exclude hε
  exact eventually_atTop.mpr ⟨A,w⟩

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {ν : ℕ → Measure X} [∀ i, IsProbabilityMeasure (ν i)]
  {N : X → ℕ} {A B : X → X}

/-- The no-split assertion of Theorem 1.1. A single lower cutoff works
for all rates in the specified range and for all configuration spaces. -/
theorem ThresholdRoot.no_split (p : ThresholdRoot t) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ a ≥ c, ∀ b ≤ t - ε,
      ∀ {μ : Measure X} [IsProbabilityMeasure μ] {ν : ℕ → Measure X}
        [∀ i, IsProbabilityMeasure (ν i)] {N : X → ℕ} {A B : X → X},
        ¬ Split μ ν N A B a b := by
  obtain ⟨c,hc,w⟩ := p.exclude hε
  refine ⟨c,hc,?_⟩
  intro a ha b hb μ _ ν _ N A B h
  exact (w a ha b h.mb hb).not_ge h.V_nonneg

theorem Split.log_bound (h : Split μ ν N A B a b) : log (1+a/b) ≤ a := by
  have d := log_pos (show 1 < 1+a/b by linarith [div_pos h.ma h.mb])
  have k := h.swap.cutoff_pos
  have w : (1:ℝ) ≤ a / log (1+a/b) :=
    (by exact_mod_cast k : (1:ℝ) ≤ cutoff b a).trans (Nat.floor_le (div_pos h.ma d).le)
  exact (one_le_div d).mp w

theorem Split.ray_lower {θ : ℝ} (h : Split μ ν N A B a (θ*a)) :
    log (1+1/θ) ≤ a := by
  have p := h.ma
  have t : 0 < θ := pos_of_mul_pos_left h.mb p.le
  rw [show (1:ℝ)/θ = a/(θ*a) by field_simp]
  exact h.log_bound

end FinitePoissonSplitting
