module

public import OscillationScale


@[expose] public section

/-! # Rational bounds for the limiting root and leading coefficient -/
open MeasureTheory Set Filter Function Real
open scoped Topology
noncomputable section
namespace FinitePoissonSplitting


variable {t : ℝ}

private lemma test_left : thresholdFn (12897636566/10000000000) < 0 := by
  have l : 19057618088/10000000000 < exp ((12897636566/10000000000)/2) := by
    have h := (abs_le.mp (exp_bound (x := (12897636566/10000000000)/2)
      (by norm_num) (show 0 < 16 by norm_num))).1
    norm_num [Finset.sum_range_succ,Nat.factorial] at h
    linarith
  have d := pow_lt_pow_left₀ l (by norm_num) (show 2 ≠ 0 by norm_num)
  rw [sq (exp _),← exp_add,add_halves] at d
  apply lt_of_mul_lt_mul_right _ (exp_pos (12897636566/10000000000)).le
  rw [thresholdFn_sign,zero_mul]
  linarith

private lemma test_right : 0 < thresholdFn (12897636567/10000000000) := by
  have l : exp ((12897636567/10000000000)/2) < 190576180896/100000000000 := by
    have h := (abs_le.mp (exp_bound (x := (12897636567/10000000000)/2)
      (by norm_num) (show 0 < 16 by norm_num))).2
    norm_num [Finset.sum_range_succ,Nat.factorial] at h
    linarith
  have d := pow_lt_pow_left₀ l (exp_pos _).le (show 2 ≠ 0 by norm_num)
  rw [sq (exp _),← exp_add,add_halves] at d
  apply lt_of_mul_lt_mul_right _ (exp_pos (12897636567/10000000000)).le
  rw [thresholdFn_sign,zero_mul]
  linarith

theorem ThresholdRoot.digits (p : ThresholdRoot t) :
    12897636566/10000000000 < t ∧ t < 12897636567/10000000000 := by
  constructor
  · by_contra! bad
    linarith [thresholdFn_strictMono.monotone bad,p.zero,test_left]
  by_contra! bad
  linarith [thresholdFn_strictMono.monotone bad,p.zero,test_right]

namespace Oscillation


lemma derivative_bounds (p : ThresholdRoot t) :
    42021767/100000000 < deriv thresholdFn t ∧
      deriv thresholdFn t < 42021769/100000000 := by
  obtain ⟨l,u⟩ := p.digits
  have r := p.pos
  have s : 1/t + t/2 - 1 = deriv thresholdFn t := by
    rw [(thresholdFn_deriv t).deriv]
    field_simp
    nlinarith [p.eqn,congrArg (fun y : ℝ => t*y) p.eqn]
  rw [← s]
  have x : 1/(12897636567/10000000000) < 1/t :=
    one_div_lt_one_div_of_lt r u
  have y : 1/t < 1/(12897636566/10000000000) :=
    one_div_lt_one_div_of_lt (by norm_num) l
  constructor <;> linarith



private lemma half_bound {x : ℝ} (hx : 0 < x) (u : x ≤ 1) :
    |sin x - (x-x^3/6+x^5/120-x^7/5040+x^9/362880)| ≤ x^10 * (11/(3628800*10)) := by
  let z : ℂ := x * Complex.I
  have nz : ‖z‖ = x := by
    simp [z,abs_of_pos hx]
  have h := Complex.exp_bound (x := z) (nz.le.trans u) (by decide : 0 < 10)
  have e := (Complex.abs_im_le_norm _).trans h
  rw [Complex.sub_im,show (Complex.exp z).im = sin x from Complex.exp_ofReal_mul_I_im x,
    Complex.im_sum,nz] at e
  norm_num [Finset.sum_range_succ,Nat.factorial,z,mul_pow,← Complex.ofReal_pow,
    Complex.mul_im,Complex.mul_re,pow_succ,Complex.I_sq] at e
  convert e using 2 <;> ring

private lemma pi_pair : 3.141592 < π ∧ π < 3.141593 := by
  have a := (abs_le.mp (half_bound (x := 3.141592/6) (by norm_num) (by norm_num))).2
  have b := (abs_le.mp (half_bound (x := 3.141593/6) (by norm_num) (by norm_num))).1
  constructor
  · by_contra! bad
    have e := Real.strictMonoOn_sin.monotoneOn
      (show π/6 ∈ Icc (-(π/2)) (π/2) from ⟨by linarith [pi_pos],by linarith [pi_pos]⟩)
      (show 3.141592/6 ∈ Icc (-(π/2)) (π/2) from
        ⟨by linarith [two_le_pi],by linarith [two_le_pi]⟩) (by linarith)
    linarith [sin_pi_div_six]
  by_contra! bad
  have e := Real.strictMonoOn_sin.monotoneOn
    (show 3.141593/6 ∈ Icc (-(π/2)) (π/2) from
      ⟨by linarith [two_le_pi],by linarith [two_le_pi]⟩)
    (show π/6 ∈ Icc (-(π/2)) (π/2) from ⟨by linarith [pi_pos],by linarith [pi_pos]⟩)
    (by linarith)
  linarith [sin_pi_div_six]
lemma square_root_bounds (p : ThresholdRoot t) :
    2846721/1000000 < √(2*π*t) ∧ √(2*π*t) < 2846722/1000000 := by
  obtain ⟨l,u⟩ := p.digits
  have pt := p.pos
  have e := Real.sq_sqrt (by positivity : 0 ≤ 2*π*t)
  have a := mul_lt_mul_of_pos_right pi_pair.1 pt
  have b := mul_lt_mul_of_pos_right pi_pair.2 pt
  constructor
  · nlinarith [Real.sqrt_nonneg (2*π*t)]
  nlinarith [Real.sqrt_nonneg (2*π*t)]

theorem leading_bounds (p : ThresholdRoot t) :
    59372/100000 < (sPlus t-sMinus t)/√t ∧
      (sPlus t-sMinus t)/√t < 593725/1000000 := by
  obtain ⟨l,u⟩ := p.digits
  obtain ⟨a,b⟩ := derivative_bounds p
  obtain ⟨c,d⟩ := square_root_bounds p
  have q : 0 < deriv thresholdFn t := by linarith
  have f := factor_pos t
  have rt := Real.sqrt_pos.mpr p.pos
  have e : (sPlus t-sMinus t)/√t = (2-t)/(√(2*π*t)*deriv thresholdFn t) := by
    rw [sPlus,sMinus]
    unfold factor
    rw [Real.sqrt_mul (by positivity : 0 ≤ 2*π)]
    ring
  rw [e,lt_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
  have s := mul_lt_mul_of_pos_right c q
  have r := mul_lt_mul_of_pos_right d q
  constructor <;> linarith

end Oscillation
end FinitePoissonSplitting
