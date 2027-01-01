module

public import Sawtooth
public import StirlingBridge

@[expose] public section

/-!
# Quantitative form of the lattice expansion

On the full interval 0 < b ≤ 13/10 and for a ≥ 10^9 the error after
the sawtooth term of V is at most 6409 / (a √(2πa)).
-/
open Real Filter
open scoped Topology
noncomputable section
namespace FinitePoissonSplitting

variable {a b : ℝ}

theorem D_expansion (ha : 10 ≤ a) (hb : 0 < b) (hu : b ≤ 3) :
    |(D a b - thresholdFn b) * normalizer a - saw a b| ≤ 6408 / a := by
  have pa : 0 < a := by linarith
  have pn := normalizer_pos pa
  let k := cutoff a b
  have t : a < (k:ℝ)+1 ∧ (k:ℝ) ≤ a+b := cutoff_bounds pa hb
  have pk : 0 < (k:ℝ) := by linarith
  have d : |a-k| ≤ 3 := abs_le.mpr ⟨by linarith,by linarith⟩
  have h := centerMass_stability pk pa d
  have e : centerMass k * normalizer a ≤ 2 := by
    have l : 4/(k:ℝ) ≤ 1 := (div_le_one pk).mpr (by linarith)
    linarith [(abs_le.mp h).2]
  have v : |saw a b * (centerMass k * normalizer a - 1)| ≤ 20/k := by
    rw [abs_mul]
    refine (mul_le_mul (saw_bounds pa hb hu) h (abs_nonneg _) (by norm_num)).trans
      (le_of_eq ?_)
    ring
  have f : |(D a b - (thresholdFn b + saw a b * centerMass k)) * normalizer a| ≤
      3184 / k := by
    rw [abs_mul, abs_of_pos pn]
    refine (mul_le_mul_of_nonneg_right (D_saw ha hb hu) pn.le).trans ?_
    change 1592 * (centerMass k / k) * normalizer a ≤ 3184 / k
    field_simp
    linarith
  have q : 3184/(k:ℝ) + 20/k ≤ 6408/a := by
    rw [← add_div,div_le_div_iff₀ pk pa]
    linarith
  rw [abs_le] at f v ⊢
  constructor <;> linarith

theorem gap_normalized (ha : 1000000000 ≤ a) :
    exp (-(a/4000)) * normalizer a ≤ 1/a := by
  have p : 0 < a := by linarith
  have e : 2*a ≤ exp (a/8000) := by
    rw [show a/8000 = a/16000+a/16000 by ring, exp_add, ← sq]
    have m := pow_le_pow_left₀ (show 0 ≤ a/16000+1 by linarith) (add_one_le_exp _) 2
    nlinarith [mul_nonneg p.le (sub_nonneg.mpr ha)]
  have h : normalizer a ≤ 4*a := by
    have w := mul_le_mul_of_nonneg_right pi_le_four p.le
    nlinarith [normalizer_sq a p.le,mul_nonneg p.le (sub_nonneg.mpr ha)]
  rw [exp_neg, inv_mul_eq_div, div_le_div_iff₀ (exp_pos _) p, one_mul,
    show a/4000 = a/8000 + a/8000 by ring, exp_add]
  exact (mul_le_mul_of_nonneg_right h p.le).trans
    ((show 4*a*a = 2*a*(2*a) by ring).le.trans (mul_self_le_mul_self (by positivity) e))

theorem V_expansion (ha : 1000000000 ≤ a) (hb : 0 < b) (hu : b ≤ 13/10) :
    |(V a b - thresholdFn b) * normalizer a - saw a b| ≤ 6409 / a := by
  have pa : 0 < a := by linarith
  have g := V_gap (a := a) (by linarith) hb hu
  have w := (mul_le_mul_of_nonneg_right g.2 (normalizer_pos pa).le).trans
    (gap_normalized ha)
  have u := mul_pos g.1 (normalizer_pos pa)
  have h := D_expansion (a := a) (by linarith) hb (by linarith)
  have r : 6409/a = 6408/a + 1/a := by ring
  rw [abs_le] at h ⊢
  constructor <;> linarith [show 0 < 1/a by positivity]

theorem V_expansion_error (ha : 1000000000 ≤ a) (hb : 0 < b) (hu : b ≤ 13/10) :
    |V a b - thresholdFn b - saw a b / √(2*π*a)| ≤ 6409 / (a*√(2*π*a)) := by
  have pa : 0 < a := by linarith
  have pn := normalizer_pos pa
  change |V a b - thresholdFn b - saw a b / normalizer a| ≤ 6409 / (a*normalizer a)
  rw [show 6409 / (a*normalizer a) = (6409/a)/normalizer a by ring, le_div_iff₀ pn]
  have h (x : ℝ) : |x| * normalizer a = |x * normalizer a| := by rw [abs_mul,abs_of_pos pn]
  rw [h, sub_mul, div_mul_cancel₀ _ pn.ne']
  exact V_expansion ha hb hu

end FinitePoissonSplitting
