module

public import Center
public import Mathlib.Analysis.SpecialFunctions.Stirling

@[expose] public section

/-!
# A quantitative normalizer for the central atom

The discrete logarithmic error bound is telescoped all the way to
the Wallis limit. This avoids any unspecified constant in Stirling's formula.
-/
open Real Filter Stirling
open scoped Topology
noncomputable section
namespace FinitePoissonSplitting

variable {k : ℕ} {a : ℝ}

def normalizer (x : ℝ) := √(2*π*x)

theorem normalizer_pos (ha : 0 < a) : 0 < normalizer a := by
  unfold normalizer
  positivity

theorem log_stirling_remainder (hk : 0 < k) :
    log (stirlingSeq k) - 1 / (12 * k) ≤ log (√π) := by
  have h : ∀ n, k ≤ n → log (stirlingSeq k) - 1 / (12 * k) ≤
      log (stirlingSeq n) - 1 / (12 * n) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih =>
      have p : 0 < (n:ℝ) := by exact_mod_cast hk.trans_le hn
      have e : 1 / (12 * (n:ℝ) * (n+1)) = 1/(12*n) - 1/(12*(n+1)) := by
        field_simp
        ring
      have d := log_stirlingSeq_sdiff_le n
      rw [e] at d
      push_cast
      linarith
  have hl := tendsto_stirlingSeq_sqrt_pi.log (show √π ≠ 0 by positivity)
  have hr : Tendsto (fun n : ℕ => 1 / (12 * (n:ℝ))) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 12)).const_div_atTop 1
  have t := hl.sub hr
  rw [sub_zero] at t
  exact ge_of_tendsto t ((eventually_ge_atTop k).mono h)

theorem centerMass_eq (hk : 0 < k) :
    centerMass k * normalizer k = √π / stirlingSeq k := by
  have p : 0 < (k:ℝ) := by exact_mod_cast hk
  have q := sqrt_pi_le_stirlingSeq hk.ne'
  have t : 0 < stirlingSeq k := lt_of_lt_of_le (by positivity) q
  rw [eq_div_iff t.ne', normalizer, mul_right_comm 2 π (k:ℝ), sqrt_mul (by positivity),
    stirlingSeq, centerMass, mass, exp_neg,
    show exp (k:ℝ) = exp 1 ^ k by simpa only [mul_one] using exp_natCast_mul k 1, div_pow]
  field_simp

theorem centerMass_estimate (hk : 0 < k) :
    1 - 1 / (12*k) ≤ centerMass k * normalizer k ∧
    centerMass k * normalizer k ≤ 1 := by
  have h := sqrt_pi_le_stirlingSeq hk.ne'
  have p : 0 < stirlingSeq k := lt_of_lt_of_le (by positivity) h
  have t : -(1/(12*(k:ℝ))) ≤ log (√π) - log (stirlingSeq k) := by
    linarith [log_stirling_remainder hk]
  have r := (add_one_le_exp _).trans (exp_le_exp.mpr t)
  rw [exp_sub, exp_log (by positivity), exp_log p] at r
  rw [centerMass_eq hk]
  exact ⟨by linarith,(div_le_one p).mpr h⟩

theorem normalizer_sq (x : ℝ) (hx : 0 ≤ x) : normalizer x ^ 2 = 2*π*x :=
  sq_sqrt (by positivity)

theorem normalizer_stability (hk : 0 < (k:ℝ)) (ha : 0 < a) (d : |a-k| ≤ 3) :
    |normalizer a - normalizer k| ≤ 3/k * normalizer k := by
  have pk := normalizer_pos hk
  have pa := normalizer_pos ha
  have e : |normalizer a - normalizer k| * (normalizer a + normalizer k) =
      2*π*|a-k| := by
    rw [← abs_of_pos (add_pos pa pk), ← abs_mul,
      show (normalizer a - normalizer k)*(normalizer a + normalizer k) =
        2*π*(a-k) by nlinarith [normalizer_sq a ha.le,normalizer_sq k hk.le],
      abs_mul, abs_of_pos (by positivity : (0:ℝ)<2*π)]
  apply le_of_mul_le_mul_right _ pk
  rw [mul_assoc, ← pow_two,normalizer_sq k hk.le,show 3/(k:ℝ)*(2*π*k) = 2*π*3 by field_simp]
  exact le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left pa.le) (abs_nonneg _))
    (e.le.trans (mul_le_mul_of_nonneg_left d (by positivity)))

theorem centerMass_stability (hk : 0 < (k:ℝ)) (ha : 0 < a) (d : |a-k| ≤ 3) :
    |centerMass k * normalizer a - 1| ≤ 4/k := by
  have m := centerMass_estimate (k := k) (by exact_mod_cast hk)
  have e : |centerMass k * (normalizer a - normalizer k)| ≤ 3/k := by
    rw [abs_mul, abs_of_pos (centerMass_pos hk)]
    refine (mul_le_mul_of_nonneg_left (normalizer_stability hk ha d)
      (centerMass_pos hk).le).trans ?_
    rw [mul_left_comm]
    exact mul_le_of_le_one_right (by positivity) m.2
  have c : 1/(12*(k:ℝ)) ≤ 1/k := by field_simp; norm_num
  have r : 4/(k:ℝ) = 3/k + 1/k := by ring
  rw [abs_le] at e ⊢
  constructor <;> linarith [show 0 < 1/(k:ℝ) by positivity]

end FinitePoissonSplitting
