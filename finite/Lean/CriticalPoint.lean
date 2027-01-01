module

public import Least

@[expose] public section

/-! # Existence and uniqueness of the crossing
The argument uses just the interval log(3/2) ≤ t ≤ log 2 for t = b/2.
No decimal numerical root is used.
-/
open MeasureTheory Set Real
noncomputable section
namespace FinitePoissonSplitting

private lemma log_step (x : ℝ) (h : 0 < x) :
    1/(x+1) ≤ log (x+1) - log x ∧ log (x+1) - log x ≤ 1/x := by
  have l := one_sub_inv_le_log_of_pos (show 0 < (x+1)/x by positivity)
  have r := log_le_sub_one_of_pos (show 0 < (x+1)/x by positivity)
  rw [log_div (by positivity) h.ne'] at l r
  have e : 1 - ((x+1)/x)⁻¹ = 1/(x+1) := by field_simp; ring
  have f : (x+1)/x - 1 = 1/x := by field_simp; ring
  rw [e] at l
  rw [f] at r
  exact ⟨l, r⟩

private lemma log_two_bounds : 5/8 < log 2 ∧ log 2 < 3/4 := by
  have h5 := log_step 5 (by norm_num)
  have h6 := log_step 6 (by norm_num)
  have h7 := log_step 7 (by norm_num)
  have h8 := log_step 8 (by norm_num)
  have h9 := log_step 9 (by norm_num)
  have e := log_div (show (10:ℝ) ≠ 0 by norm_num) (show (5:ℝ) ≠ 0 by norm_num)
  rw [show (10:ℝ)/5 = 2 by norm_num] at e
  norm_num at h5 h6 h7 h8 h9
  constructor <;> linarith

private lemma log_three_halves : log (3/2) < 23/50 := by
  have h4 := log_step 4 (by norm_num)
  have h5 := log_step 5 (by norm_num)
  norm_num at h4 h5
  rw [show (3:ℝ)/2 = 6/4 by norm_num, log_div (by norm_num) (by norm_num)]
  linarith

private def curve (t : ℝ) := 2*t / (exp t - 1)

private lemma gap_left : gap (curve (log (3/2))) (2*log (3/2)) < 0 := by
  let z : ℝ := log (3/2)
  have e : exp z = 3/2 := exp_log (by norm_num)
  have k : curve z = 4*z := by unfold curve; rw [e]; ring
  have e2 : exp (2*z) = 9/4 := by rw [two_mul, exp_add, e]; norm_num
  have e4 : exp (4*z) = 81/16 := by rw [show 4*z = 2*z+2*z by ring, exp_add, e2]; norm_num
  change gap (curve z) (2*z) < 0
  rw [k, gap, cosh_eq, cosh_eq, exp_neg, exp_neg, e2, e4]
  have l : z < 23/50 := log_three_halves
  norm_num
  linarith

private lemma gap_right : 0 < gap (curve (log 2)) (2*log 2) := by
  have e : exp (log 2) = 2 := exp_log (by norm_num)
  have k : curve (log 2) = 2*log 2 := by unfold curve; rw [e]; ring
  have e2 : exp (2*log 2) = 4 := by rw [two_mul, exp_add, e]; norm_num
  rw [k, gap, cosh_eq, exp_neg, e2]
  norm_num
  linarith [log_two_bounds.1]

private lemma curve_info (t : ℝ) (pos : 0 < t) (lt : t < log 2) :
    2*t < curve t ∧ 2 ≤ cosh (curve t) ∧ curve t + 2*t < 3 ∧
      (curve t + 2*t)^2 = exp (2*t) * (curve t)^2 := by
  have lo := log_two_bounds.1
  have hi := log_two_bounds.2
  have hp : 0 < log 2 := by linarith
  have e : exp (log 2) = 2 := exp_log (by norm_num)
  have d : 0 < exp t - 1 := sub_pos.mpr (one_lt_exp_iff.mpr pos)
  have cc : curve t * (exp t - 1) = 2*t := div_mul_cancel₀ _ d.ne'
  have bigger : 2 * log 2 < curve t := by
    have de := strictConvexOn_exp.secant_strict_mono
      (a := 0) (x := t) (y := log 2) (mem_univ _) (mem_univ _) (mem_univ _)
      pos.ne' hp.ne' lt
    rw [e, exp_zero, sub_zero, sub_zero, div_lt_div_iff₀ pos hp] at de
    apply (lt_div_iff₀ d).mpr
    linarith
  have rel : curve t + 2*t = exp t * curve t := by linarith
  have sum : curve t + 2*t < 4 * log 2 := by
    have de := strictConvexOn_exp.secant_strict_mono
      (a := 0) (x := -log 2) (y := -t) (mem_univ _) (mem_univ _) (mem_univ _)
      (by linarith) (by linarith) (by linarith)
    rw [exp_neg (log 2), e, exp_zero, sub_zero, sub_zero, div_neg, div_neg,
        neg_lt_neg_iff, div_lt_div_iff₀ pos hp] at de
    have eq : (curve t + 2*t) * exp (-t) = curve t := by
      rw [rel, mul_right_comm, ← exp_add, add_neg_cancel, exp_zero, one_mul]
    have w : t*2 < 4 * log 2 * (1-exp (-t)) := by linarith
    have gt : 0 < 1 - exp (-t) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
    apply lt_of_mul_lt_mul_right _ gt.le
    linarith
  have hp4 : 4 < exp (curve t) := by
    have e4 : exp (2*log 2) = 4 := by rw [two_mul, exp_add, e]; norm_num
    exact e4 ▸ (exp_lt_exp.mpr bigger)
  refine ⟨by linarith, ?_, by linarith, ?_⟩
  · rw [cosh_eq]
    linarith [exp_pos (-(curve t))]
  · rw [rel, mul_pow, two_mul t, exp_add]
    ring

/-- The two equality constraints meet at a strictly asymmetric pair. -/
theorem exists_critical : ∃ u v, Critical u v ∧ v < u := by
  let S := Icc (log (3/2)) (log 2)
  have hp : 0 < log (3/2) := log_pos (by norm_num)
  have lt : log (3/2) < log 2 := log_lt_log (by norm_num) (by norm_num)
  have hc : ContinuousOn curve S := by
    have n : ContinuousOn (fun t : ℝ => 2*t) S := continuousOn_const.mul continuousOn_id
    have d : ContinuousOn (fun t : ℝ => exp t - 1) S :=
      continuous_exp.continuousOn.sub continuousOn_const
    exact n.div d fun t ht => (sub_pos.mpr (one_lt_exp_iff.mpr (hp.trans_le ht.1))).ne'
  have hm : ContinuousOn (fun t : ℝ => 2*t) S := continuousOn_const.mul continuousOn_id
  have h : ContinuousOn (fun t => gap (curve t) (2*t)) S := by
    have a := continuous_cosh.comp_continuousOn hc
    have b := continuous_cosh.comp_continuousOn hm
    exact ((((a.mul b).add continuousOn_const).add (hc.add hm)).sub
      (continuous_exp.comp_continuousOn hc)).sub (continuous_exp.comp_continuousOn hm)
  obtain ⟨t, ht, z⟩ := intermediate_value_Icc lt.le h ⟨gap_left.le, gap_right.le⟩
  change gap (curve t) (2*t) = 0 at z
  have pt := hp.trans_le ht.1
  have st : t < log 2 := lt_of_le_of_ne ht.2 (fun e => by
    rw [e] at z
    exact gap_right.ne' z)
  obtain ⟨ord, big, small, eq⟩ := curve_info t pt st
  exact ⟨curve t, 2*t, ⟨by positivity, ord.le, small, big, eq, z⟩, ord⟩

theorem Critical.unique {a b u v : ℝ} (p : Critical a b) (q : Critical u v) :
    a = u ∧ b = v := by
  rcases le_total (a+b) (u+v) with h|h
  · exact q.minimizes (p.pos.trans_le p.ord) p.pos p.pair.le p.parity.ge h
  · obtain ⟨h1,h2⟩ := p.minimizes (q.pos.trans_le q.ord) q.pos q.pair.le q.parity.ge h
    exact ⟨h1.symm,h2.symm⟩

end FinitePoissonSplitting
