module

public import LowBounds
public import LowRay

@[expose] public section

/-! # Nonnegative three-projection tables on the short ray and locally -/
open Real Set Filter PoissonGroups
open scoped Topology
noncomputable section
namespace FinitePoissonSplitting
namespace Minimum
open Arms

variable {a b t : ℝ}

namespace Band

variable (s : Band a b t)
include s

lemma corner_nonneg (T : Plan a b L) (i j : ℕ) : 0 ≤ corner a b T.z i j := by
  unfold corner
  split
  · exact zero_le_one
  · rw [s.singleton_left]; exact (mul_pos s.pl s.px).le
  · rw [s.singleton_right]; exact (mul_pos s.pl s.py).le
  · linarith [show w a b = p a b - u a b from rfl,s.p_low,s.w_h]
  · exact s.w_pos.le
  · linarith [s.third,s.w_h,d_nonneg a b,s.e_bound]
  · linarith [s.w_l,s.tiny,e_nonneg a b]
  · exact s.parity
  · linarith [s.r3_low T,s.cube_lo]
  · linarith [s.q3_low T]
  · linarith [s.r4_low T,s.cube_lo]
  · linarith [s.q4_low T]
  · exact s.t32_nonneg T
  · exact le_rfl

lemma margins_of (T : Plan a b L) : Trial.Margins a b (total a b T.z) :=
  margins s.pa s.pb T (s.corner_nonneg T)

theorem count_plan : ∃ T : Plan a b L,
    Trial.Margins a b (total a b T.z) ∧ ∀ n, diag (total a b T.z) n = P a b n :=
  ⟨s.regular.room.plan,s.margins_of _,diagonal _⟩

end Band

lemma local_strip (h : Critical a b) : ∀ᶠ z : ℝ × ℝ in 𝓝 (a,b), Strip z.1 z.2 1 := by
  have k := critical_box h
  have f : ContinuousAt (fun z : ℝ × ℝ => z.1) (a,b) := continuousAt_fst
  have g : ContinuousAt (fun z : ℝ × ℝ => z.2) (a,b) := continuousAt_snd
  have eu : exp a ≤ (2132244/1000000)^2 := by
    have v := (exp_le_exp.mpr (div_le_div_of_nonneg_right k.au (by norm_num : (0:ℝ) ≤ 2))).trans box_hi
    exact (exp_sq (exp_pos _) le_rfl v).2
  have u : 17035742154986/10000000000000 ≤ exp (b/2) :=
    left_exp.1.trans (exp_le_exp.mpr (by linarith [k.bl]))
  have v : exp (b/2) ≤ 17035742156695/10000000000000 :=
    (exp_le_exp.mpr (by linarith [k.bu])).trans right_exp.2
  have q := exp_sq (by norm_num) u v
  have a1 : ∀ᶠ z : ℝ × ℝ in 𝓝 (a,b), z.1 ∈ Icc (151434/100000) (151436/100000) :=
    f.preimage_mem_nhds (Icc_mem_nhds (by linarith [k.al]) (by linarith [k.au]))
  have b1 : ∀ᶠ z : ℝ × ℝ in 𝓝 (a,b), z.2 ∈ Icc (106545/100000) (106547/100000) :=
    g.preimage_mem_nhds (Icc_mem_nhds (by linarith [k.bl]) (by linarith [k.bu]))
  have a2 : ∀ᶠ z : ℝ × ℝ in 𝓝 (a,b), exp z.1 ∈ Icc (454645/100000) (454647/100000) :=
    (show ContinuousAt (fun z : ℝ × ℝ => exp z.1) (a,b) by fun_prop).preimage_mem_nhds (Icc_mem_nhds (by linarith [k.el]) (by linarith))
  have b2 : ∀ᶠ z : ℝ × ℝ in 𝓝 (a,b), exp z.2 ∈ Icc (290216/100000) (290217/100000) :=
    (show ContinuousAt (fun z : ℝ × ℝ => exp z.2) (a,b) by fun_prop).preimage_mem_nhds (Icc_mem_nhds (by linarith [q.1]) (by linarith [q.2]))
  filter_upwards [a1,b1,a2,b2] with z ha hb he hf
  refine ⟨le_rfl,by norm_num,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    simp only [sub_self,mul_zero,add_zero,mul_one] <;>
    first | exact ha.1 | exact ha.2 | exact hb.1 | exact hb.2 |
            exact he.1 | exact he.2 | exact hf.1 | exact hf.2

lemma local_band (h : Critical a b) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 (a,b), Strip z.1 z.2 1 ∧
      (0 ≤ D z.1 z.2 → 0 ≤ gap z.1 z.2 → Band z.1 z.2 1) := by
  have c : ContinuousAt (fun z : ℝ × ℝ => gap z.1 z.2) (a,b) := by
    unfold gap
    fun_prop
  have q : ∀ᶠ z : ℝ × ℝ in 𝓝 (a,b), gap z.1 z.2 < 1/10000 :=
    c.eventually_lt continuousAt_const (by change gap a b < _; linarith [h.parity])
  filter_upwards [local_strip h,q] with z hz v
  exact ⟨hz,fun p r => ⟨hz,p,r,by linarith,max_le (by norm_num) (by linarith)⟩⟩

theorem ray_counts (h : Critical a b) (lo : 1 ≤ t) (hi : t ≤ 43/40) :
    ∃ T : Plan (a*t) (b*t) L,
      Trial.Margins (a*t) (b*t) (total (a*t) (b*t) T.z) ∧
      ∀ n, diag (total (a*t) (b*t) T.z) n = P (a*t) (b*t) n :=
  (ray_band h lo hi).count_plan

end Minimum
end FinitePoissonSplitting
