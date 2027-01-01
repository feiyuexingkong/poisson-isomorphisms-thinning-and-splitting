module

public import ComponentWindow
public import LimitTheorem

@[expose] public section

/-! # First-order scale of the moving boundary -/
open MeasureTheory Set Filter Function Real
open scoped Topology
noncomputable section
namespace FinitePoissonSplitting
namespace Oscillation


def factor (x : ℝ) := √(2*π) * deriv thresholdFn x
def sMinus (t : ℝ) := (1+t)/(3*factor t)
def sPlus (t : ℝ) := (7-2*t)/(3*factor t)

variable {t b a x u v w z : ℝ}

lemma factor_pos (x : ℝ) : 0 < factor x := by
  have d : 0 < deriv thresholdFn x := by
    refine lt_of_lt_of_le ?_ (thresholdFn_deriv_lb x)
    rw [sub_pos,exp_neg,inv_eq_one_div,one_div_lt_one_div (by positivity) (by norm_num)]
    linarith [add_one_le_exp 2]
  exact mul_pos (by positivity) d

lemma factor_cont : Continuous factor := by
  have e : factor = fun x => √(2*π) * (1/2 + (1-x)*exp (-x)) := by
    ext x
    rw [factor,(thresholdFn_deriv x).deriv]
  rw [e]
  fun_prop

lemma sMinus_pos (p : ThresholdRoot t) : 0 < sMinus t :=
  div_pos (by linarith [p.pos]) (mul_pos (by norm_num) (factor_pos t))

lemma s_order (p : ThresholdRoot t) : sMinus t < sPlus t :=
  div_lt_div_of_pos_right (by linarith [p.bounds.2]) (mul_pos (by norm_num) (factor_pos t))

structure Bands (t u v w z : ℝ) : Prop where
  pos : 0 < u
  lo : u < sMinus t
  lo' : sMinus t < v
  mid : v < w
  hi' : w < sPlus t
  hi : sPlus t < z

lemma Bands.uv (h : Bands t u v w z) : u < v := h.lo.trans h.lo'
lemma Bands.wz (h : Bands t u v w z) : w < z := h.hi'.trans h.hi

lemma exists_bands (p : ThresholdRoot t) : ∃ u v w z, Bands t u v w z := by
  obtain ⟨v,lv,hv⟩ := exists_between (s_order p)
  obtain ⟨w,lw,hw⟩ := exists_between hv
  obtain ⟨u,lu,hu⟩ := exists_between (sMinus_pos p)
  exact ⟨u,v,w,sPlus t + 1,lu,hu,lv,lw,hw,by linarith⟩

lemma linearize (p : ThresholdRoot t) (h : b ≤ t) (a : ℝ) :
    ∃ x ∈ Icc b t, thresholdFn b * normalizer a =
      -((t-b)*√a) * factor x := by
  rcases h.eq_or_lt with rfl|l
  · exact ⟨b,⟨le_rfl,le_rfl⟩,by simp [p.zero]⟩
  obtain ⟨x,hx,e⟩ := exists_hasDerivAt_eq_slope thresholdFn
    (fun y => 1/2+(1-y)*exp (-y)) l
    (fun y _ => (thresholdFn_deriv y).continuousAt.continuousWithinAt)
    (fun y _ => thresholdFn_deriv y)
  rw [← (thresholdFn_deriv x).deriv,p.zero,eq_div_iff (sub_pos.mpr l).ne'] at e
  have q : thresholdFn b = -(deriv thresholdFn x*(t-b)) := by linarith
  refine ⟨x,⟨hx.1.le,hx.2.le⟩,?_⟩
  rw [q,normalizer,factor,sqrt_mul (by positivity : 0 ≤ 2*π)]
  ring

end Oscillation
end FinitePoissonSplitting
