module

public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

open Finset
noncomputable section
namespace RenewalSymmetry

/-! Positive half-power coefficients for reflection-equivariant renewal coding. -/

def coeff (n : ℕ) : ℝ := n.centralBinom / (4 : ℝ)^n

@[simp] lemma coeff_zero : coeff 0 = 1 := by simp [coeff]

lemma coeff_pos (n : ℕ) : 0 < coeff n :=
  div_pos (by exact_mod_cast Nat.centralBinom_pos n) (by positivity)

lemma coeff_le (n : ℕ) : coeff n ≤ 1 := by
  apply div_le_one_of_le₀ _ (by positivity)
  exact_mod_cast Nat.centralBinom_le_four_pow n

lemma coeff_step (n : ℕ) :
    2 * (n + 1 : ℕ) * coeff (n+1) = (2 * (n : ℝ) + 1) * coeff n := by
  have h : ((n:ℝ) + 1) * (n + 1).centralBinom =
      2 * (2 * n + 1) * (n.centralBinom:ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  simp only [coeff,pow_succ,Nat.cast_add,Nat.cast_one]
  field_simp
  linarith only [h]

def conv (n : ℕ) := ∑ k ∈ range (n+1), coeff k * coeff (n-k)

def moment (n : ℕ) := ∑ k ∈ range (n+1), (k:ℝ) * coeff k * coeff (n-k)

lemma twice_moment (n : ℕ) : 2 * moment n = (n:ℝ) * conv n := by
  unfold conv moment
  rw [two_mul]
  conv_lhs => lhs; rw [← sum_range_reflect (fun k => (k:ℝ) * coeff k * coeff (n-k)) (n+1)]
  simp only [Nat.add_sub_cancel]
  rw [← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro i hi
  have h : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [Nat.sub_sub_self h,Nat.cast_sub h]
  ring

lemma twice_step (n : ℕ) : 2 * moment (n+1) = 2 * moment n + conv n := by
  unfold moment conv
  rw [sum_range_succ' (n := n + 1), Nat.cast_zero, zero_mul, zero_mul, add_zero,
    mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [Nat.succ_sub_succ_eq_sub]
  have h := congrArg (fun z => z * coeff (n-i)) (coeff_step i)
  linarith only [h]

/-- The antidiagonal mass is exactly one for every n. -/
theorem conv_eq_one (n : ℕ) : conv n = 1 := by
  induction n with
  | zero => simp [conv]
  | succ n ih =>
    have h := twice_step n
    rw [twice_moment,twice_moment,ih] at h
    apply mul_left_cancel₀ (show (↑(n + 1) : ℝ) ≠ 0 by positivity)
    rw [h]
    simp


def series (b : ℝ) := ∑' n : ℕ, coeff n * b^n

variable {b : ℝ}

lemma dominated (hb : 0 ≤ b) (n : ℕ) : coeff n * b^n ≤ b^n :=
  mul_le_of_le_one_left (by positivity) (coeff_le n)

lemma conv_series (hb : 0 ≤ b) (h : b < 1) : Summable fun n : ℕ => coeff n * b^n :=
  Summable.of_nonneg_of_le (fun n => mul_nonneg (coeff_pos n).le (by positivity))
    (dominated hb) (summable_geometric_of_lt_one hb h)

lemma series_range (hb : 0 ≤ b) (h : b < 1) :
    0 < series b ∧ series b ≤ (1-b)⁻¹ := by
  have hs := conv_series hb h
  constructor
  · exact hs.tsum_pos (fun n => mul_nonneg (coeff_pos n).le (by positivity)) 0 (by simp)
  · rw [← tsum_geometric_of_lt_one hb h]
    exact hs.tsum_le_tsum (dominated hb) (summable_geometric_of_lt_one hb h)

/-- The convolution square of the positive series is the geometric series. -/
theorem series_square (hb : 0 ≤ b) (h : b < 1) :
    series b ^ 2 = (1-b)⁻¹ := by
  have hm : Summable fun n : ℕ => ‖coeff n * b^n‖ := by
    have pos (n : ℕ) : 0 ≤ coeff n * b^n := mul_nonneg (coeff_pos n).le (by positivity)
    simpa only [Real.norm_eq_abs,abs_of_nonneg (pos _)] using conv_series hb h
  rw [series,pow_two,tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hm hm,
    ← tsum_geometric_of_lt_one hb h]
  apply tsum_congr
  intro n
  calc
    _ = conv n * b^n := by
      rw [conv,sum_mul]
      apply sum_congr rfl
      intro k hk
      have he : b^k * b^(n-k) = b^n := by
        rw [← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hk))]
      calc
        _ = (coeff k * coeff (n-k)) * (b^k * b^(n-k)) := by ring
        _ = _ := by rw [he]
    _ = _ := by rw [conv_eq_one,one_mul]


/-- Laplace transform of the law of the first success. Here a and b are
the transforms of the success and failure subprobabilities. -/
def firstHit (a b : ℝ) := a / (1 - b)

/-- Transform of the subprobability reweighted by the half-power coefficients. -/
def halfSeries (a b : ℝ) := ∑' n : ℕ, coeff n * (a * b^n)

def renewalRatio (f m : ℝ) := m^2 / (1 - f)

lemma firstHit_series (a : ℝ) (hb : 0 ≤ b) (h : b < 1) :
    (∑' n : ℕ, a * b^n) = firstHit a b := by
  rw [tsum_mul_left,tsum_geometric_of_lt_one hb h,firstHit,div_eq_mul_inv]

lemma halfSeries_eq (a b : ℝ) : halfSeries a b = a * series b := by
  rw [series, ← tsum_mul_left]
  exact tsum_congr fun _ => mul_left_comm _ _ _

/-- Multiplying a geometric mixture by these coefficients preserves
positivity and gives a dominated mixture. Valid also at transform parameter 0. -/
theorem halfSeries_bounds {a : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (h : b < 1) :
    0 < halfSeries a b ∧ halfSeries a b ≤ firstHit a b := by
  rw [halfSeries_eq,firstHit,div_eq_mul_inv]
  exact ⟨mul_pos ha (series_range hb h).1,
    mul_le_mul_of_nonneg_left (series_range hb h).2 ha.le⟩

/-- Equality of the two renewal ratios at any positive Laplace argument. -/
theorem transfer {a : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (h : a+b < 1) :
    0 < halfSeries a b ∧ halfSeries a b ≤ firstHit a b ∧ firstHit a b < 1 ∧
    renewalRatio (a+b) (a/2) = renewalRatio (firstHit a b) (halfSeries a b/2) := by
  have h' : b < 1 := by linarith
  have d := sub_pos.mpr h'
  have p : firstHit a b < 1 := (div_lt_one d).mpr (by linarith)
  have q := sub_pos.mpr p
  have v := sub_pos.mpr h
  obtain ⟨t,u⟩ := halfSeries_bounds ha hb h'
  refine ⟨t,u,p,?_⟩
  rw [renewalRatio,renewalRatio,halfSeries_eq,div_pow,div_pow,mul_pow,series_square hb h']
  field_simp
  rw [firstHit]
  field_simp
  ring


/-- Two candidate gap transforms are equal if their renewal quotients agree.
The two displayed hypotheses are the probabilistic renewal identities. -/
theorem transforms_equal {a x y : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (h : a+b < 1)
    (hx : x < 1) (hy : y < 1)
    (fx : x / (1-x) = renewalRatio (a+b) (a/2))
    (fy : y / (1-y) = renewalRatio (firstHit a b) (halfSeries a b / 2)) : x = y := by
  have e := fx.trans ((transfer ha hb h).2.2.2.trans fy.symm)
  have g := (div_eq_div_iff (sub_pos.mpr hx).ne' (sub_pos.mpr hy).ne').mp e
  linarith

/-- After the bounded-hazard step, successes with transform d times the
survival transform give a first-hit transform independent of the source. -/
theorem common_hit {f d z : ℝ} (hf : f < 1) (hd : 0 < d) (hz : 0 < z) :
    firstHit (d * ((1-f)/z)) (f-d*((1-f)/z)) = d / (z+d) := by
  have p := sub_pos.mpr hf
  have b : 0 < 1 - (f - d*((1-f)/z)) := by
    have t : 0 < d*((1-f)/z) := by positivity
    linarith
  rw [firstHit, div_eq_div_iff b.ne' (by positivity : z+d ≠ 0)]
  field_simp
  ring

end RenewalSymmetry
