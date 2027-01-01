module

public import LowStrip

@[expose] public section

/-! # The positions of the two singleton corrections -/
open Real Set PoissonGroups
noncomputable section
namespace FinitePoissonSplitting
namespace Minimum
open Arms

variable {a b t : ℝ}

lemma parametrize (lo : 1 ≤ t) (hi : t < 43/40) :
    ∃ z : ℝ, 0 ≤ z ∧ t = 1 + (3/40)*z/(1+z) := by
  let z := (t-1)/(43/40-t)
  have p : 0 < 43/40-t := by linarith
  have q : 0 ≤ z := div_nonneg (sub_nonneg.mpr lo) p.le
  refine ⟨z,q,?_⟩
  have f : 0 < 1+z := by positivity
  rw [← sub_eq_iff_eq_add',eq_div_iff f.ne']
  have v : z * (43/40-t) = t-1 := div_mul_cancel₀ _ p.ne'
  linarith

lemma bias_bound (lo : 1 ≤ t) (hi : t ≤ 43/40) :
    (258/100*t-92/100*t^3)*(263/1000-42/100*(t-1)) ≤
      4588/10000 - 1284/1000*(t-1) + 3327/1000*(t-1)^2 := by
  rcases hi.eq_or_lt with rfl|h
  · norm_num
  obtain ⟨z,hz,rfl⟩ := parametrize lo h
  field_simp
  rw [← sub_nonneg]
  ring_nf
  positivity

namespace Strip

variable (r : Strip a b t)
include r

lemma w_min : 4588/10000 - 1284/1000*(t-1) + 3327/1000*(t-1)^2 ≤ w a b := by
  rw [w,p_eq,u]
  have q := r.pos
  have h := pow_le_pow_left₀ (by positivity) r.loL 2
  linarith [r.loL,r.eu,r.fu,r.one,sq_nonneg (t-1)]

lemma w_l : 3/10 ≤ w a b := by
  linarith [r.w_min,sq_nonneg (t-1),r.top]

lemma w_h : w a b ≤ 47/100 := by
  rw [w,p_eq,u]
  have h := pow_le_pow_left₀ r.pl.le r.hiL 2
  linarith [r.hiL,r.el,r.fl,r.one,mul_nonneg (sub_nonneg.mpr r.one) (sub_nonneg.mpr r.top)]

lemma w_pos : 0 < w a b := by linarith [r.w_l]

lemma D_upper : D a b ≤ 2/5 := by
  rw [D_eq]
  have pa := r.pa
  have pt := r.pos
  have u : exp b * a^2 ≤ 315/100*(151436/100000*t)^2 := by
    have := r.hiF
    have := r.au
    gcongr
  have v := pow_le_pow_left₀ (by positivity) r.loL 2
  linarith [pow_le_pow_left₀ pt.le r.top 2]

lemma third : 14/5 ≤ P a b 3 := by
  norm_num [P,expTerm,Nat.factorial]
  linarith [pow_le_pow_left₀ (by norm_num) r.l0 3]

lemma c_min : 2/5 ≤ c a b := by
  have s : w a b / x a b ≤ 215/100 :=
    (div_le_iff₀ r.px).mpr (by linarith [r.w_h,r.x_low])
  rw [c]
  linarith [r.l0]

lemma c_max : c a b ≤ 92/100*t^3 := by
  have q : 0 ≤ 258/100*t-92/100*t^3 := by linarith [r.one,r.cube_hi]
  have v : a+b-92/100*t^3 ≤ w a b / x a b := by
    rw [le_div_iff₀ r.px]
    exact (mul_le_mul (by linarith [r.hiL,r.one]) r.x_high r.px.le q).trans
      ((bias_bound r.one r.top).trans r.w_min)
  rw [c]
  linarith

lemma c4_min : 0 ≤ c4 a b t := by
  rw [c4,c5]
  linarith [r.c_min,r.cube_hi]

lemma c4_max : c4 a b t ≤ 63/100*t^3 := by
  rw [c4,c5]
  linarith [r.c_max]

lemma c5_min : 0 ≤ c5 t := by rw [c5]; linarith [r.cube_lo]

lemma c4_x : c4 a b t*x a b ≤ 22/100 := by
  have v : c4 a b t ≤ 63/100*(5/4) := by linarith [r.c4_max,r.cube_hi]
  linarith [mul_le_mul v r.xu r.px.le (by norm_num)]

lemma c4_y : c4 a b t*y a b + 3/1000 ≤ 495/1000*t^3 := by
  have v := mul_le_mul_of_nonneg_left r.yu r.c4_min
  linarith [r.c4_max,r.cube_lo]

lemma c5_x : c5 t*x a b ≤ 1/10 := by
  have v := mul_le_mul_of_nonneg_left r.xu r.c5_min
  rw [c5] at *
  linarith [r.cube_hi]

lemma c5_y : c5 t*y a b ≤ 23/100*t^3 := by
  have v := mul_le_mul_of_nonneg_left r.yu r.c5_min
  rw [c5] at *
  linarith [r.cube_lo]

end Strip

lemma Band.e_bound (r : Band a b t) : e a b ≤ 2/5 :=
  max_le (by norm_num) (by linarith [r.parity,r.D_upper])

lemma Band.d_le_gap (r : Band a b t) : d a b ≤ gap a b :=
  max_le r.parity (by linarith [r.pair])

end Minimum
end FinitePoissonSplitting
