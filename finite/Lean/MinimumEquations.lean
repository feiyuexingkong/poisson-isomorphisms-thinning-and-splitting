module

public import CriticalPoint
public import EqualBoundary
public import PoissonMedianUpper
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

@[expose] public section

/-!
# The minimum equations without extra side conditions

The pair equation has a second, negative algebraic branch. The parity
equation excludes this branch even when positivity of a is not assumed.
-/
open Real Set
noncomputable section
namespace FinitePoissonSplitting

variable {a b t z : ℝ}

def MinimumEquations (a b : ℝ) : Prop :=
  0 < b ∧ b < log 4 ∧ exp b * a^2 = (a+b)^2 ∧
  cosh a * cosh b + 1 + a + b = exp a + exp b

theorem Critical.equations (p : Critical a b) (h : b < a) : MinimumEquations a b := by
  have pa := p.pos.trans h
  refine ⟨p.pos,?_,p.pair.symm,?_⟩
  · have u : exp (b/2) < 2 := lt_of_mul_lt_mul_right
      (by linarith [p.half] : exp (b/2)*a < 2*a) pa.le
    have v : b/2 < log 2 := exp_lt_exp.mp (by rwa [exp_log (by norm_num)])
    rw [log_four_eq]
    linarith
  · have g := p.parity
    unfold gap at g
    linarith

theorem neg_gap (hz : 0 ≤ z) (ht : z < t) (hu : t < log 2) : gap (-z) (2*t) < 0 := by
  have pt := hz.trans_lt ht
  have c : 1 < cosh t := by
    simpa only [cosh_zero] using (cosh_lt_cosh.mpr
      (show |(0:ℝ)| < |t| by rw [abs_zero,abs_of_pos pt]; exact pt))
  have q := sinh_pos_iff.mpr pt
  have s : sinh t < 1 := by
    have l := sinh_lt_sinh.mpr hu
    rw [sinh_eq (log 2),exp_neg,exp_log (by norm_num)] at l
    linarith
  have w := compare_values ht.le (f := fun x => sinh x - x) (g := fun x => cosh x - 1)
    (fun x _ => (hasDerivAt_sinh x).sub (hasDerivAt_id' x))
    (fun x _ => sub_nonneg.mpr (one_le_cosh x))
  have d := cosh_le_cosh.mpr (show |z| ≤ |t| by rw [abs_of_nonneg hz,abs_of_pos pt]; exact ht.le)
  have m := mul_le_mul_of_nonneg_right (sub_le_sub_left (show cosh t ≥ cosh z from d) 1)
    (sub_nonneg.mpr (one_le_cosh (2*t)))
  have e : gap (-z) (2*t) =
      (cosh z-1)*(cosh (2*t)-1) + (sinh z-z) - (sinh (2*t)-2*t) := by
    rw [gap, cosh_neg,cosh_eq,cosh_eq,sinh_eq,sinh_eq]
    ring
  have u : (cosh t-1)*(cosh (2*t)-1) + (sinh t-t) - (sinh (2*t)-2*t) =
      2*(cosh t-1)*sinh t*(sinh t-1) + (t-sinh t) := by
    have g : cosh (2*t) = 1 + 2*sinh t^2 := by
      rw [two_mul, cosh_add]
      linarith [cosh_sq_sub_sinh_sq t]
    rw [g,two_mul t,sinh_add]
    ring
  have r := mul_neg_of_pos_of_neg
    (mul_pos (mul_pos (show (0:ℝ) < 2 by norm_num) (sub_pos.mpr c)) q) (sub_neg.mpr s)
  linarith [self_le_sinh_iff.mpr pt.le]

theorem MinimumEquations.positive (h : MinimumEquations a b) : 0 < a := by
  obtain ⟨p,l,e,g⟩ := h
  have n : a ≠ 0 := by
    intro m
    rw [m] at e
    nlinarith
  have d : 0 < 2*a+b := by
    apply pos_of_mul_pos_left _ p.le
    nlinarith [mul_pos (sub_pos.mpr (one_lt_exp_iff.mpr p)) (sq_pos_of_ne_zero n)]
  by_contra! m
  rw [log_four_eq] at l
  have r := neg_gap (neg_nonneg.mpr m) (t := b/2) (by linarith) (by linarith)
  rw [neg_neg, mul_div_cancel₀ b (by norm_num : (2:ℝ) ≠ 0), gap] at r
  linarith

theorem MinimumEquations.critical (h : MinimumEquations a b) : Critical a b := by
  have pa := h.positive
  obtain ⟨p,l,e,g⟩ := h
  rw [log_four_eq] at l
  have pt : 0 < b/2 := by positivity
  have hp : 0 < log 2 := by linarith
  have ht : b/2 < log 2 := by linarith
  have ex : exp (log 2) = 2 := exp_log (by norm_num)
  have f : a+b = exp (b/2)*a := by
    have s : (exp (b/2)*a)^2 = (a+b)^2 := by
      rw [mul_pow, sq (exp _),← exp_add,show b/2+b/2 = b by ring, e]
    nlinarith [mul_pos (exp_pos (b/2)) pa]
  have bigger : 2 * log 2 < a := by
    have w := strictConvexOn_exp.secant_strict_mono (a := 0) (x := b/2) (y := log 2)
      (mem_univ _) (mem_univ _) (mem_univ _) pt.ne' hp.ne' ht
    rw [ex, exp_zero, sub_zero, sub_zero, div_lt_div_iff₀ pt hp] at w
    apply lt_of_mul_lt_mul_right _ p.le
    linarith [mul_lt_mul_of_pos_right w pa,congrArg (fun z => z*log 2) f]
  have total : a+b < 4*log 2 := by
    have w := strictConvexOn_exp.secant_strict_mono
      (a := 0) (x := -log 2) (y := -(b/2)) (mem_univ _) (mem_univ _) (mem_univ _)
      (by linarith) (by linarith) (by linarith)
    rw [exp_neg (log 2),ex,exp_zero,sub_zero,sub_zero,div_neg,div_neg,
      neg_lt_neg_iff,div_lt_div_iff₀ pt hp] at w
    have eq : (a+b) * exp (-(b/2)) = a := by
      rw [f,mul_right_comm,← exp_add,add_neg_cancel,exp_zero,one_mul]
    apply lt_of_mul_lt_mul_right _ p.le
    linarith [mul_lt_mul_of_pos_right w (add_pos pa p),congrArg (fun z => z*log 2) eq]
  refine ⟨p,by linarith,by linarith [log_two_bracket.2],?_,e.symm,?_⟩
  · have q := exp_lt_exp.mpr bigger
    rw [two_mul, exp_add,ex] at q
    rw [cosh_eq]
    linarith [exp_pos (-a)]
  · rw [gap]
    linarith

theorem minimum_equations_unique :
    ∃! p : ℝ × ℝ, MinimumEquations p.1 p.2 := by
  obtain ⟨u,v,h,o⟩ := exists_critical
  refine ⟨(u,v),h.equations o,?_⟩
  rintro ⟨a,b⟩ e
  obtain ⟨r,s⟩ := e.critical.unique h
  exact Prod.ext r s

end FinitePoissonSplitting
