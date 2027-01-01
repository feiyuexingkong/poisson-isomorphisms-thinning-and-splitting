module

public import InteriorWeight

@[expose] public section

/-! # Explicit central mass bounds for the lower-half construction -/
open MeasureTheory Set Filter Function Real PoissonGroups
open scoped Topology
noncomputable section
namespace FinitePoissonSplitting
namespace Closing


variable {a b : ℝ} {K n : ℕ}

lemma exp_one : exp 1 ≤ 4 := by
  have e := exp_bound_div_one_sub_of_interval (x := 1/2) (by norm_num) (by norm_num)
  rw [show (1:ℝ) = 1/2+1/2 by norm_num,exp_add]
  nlinarith [exp_pos (1/2)]

namespace Band
variable (h : Band a b K)
include h

lemma center_small (hl : K ≤ n+20000000) : mass a n ≤ 1/10^18 := by
  have e : (K:ℝ) ≤ n+20000000 := by exact_mod_cast hl
  have w := mass_uniform_bound (k := n) h.pa (d := 10^20) (by norm_num)
    (by push_cast;linarith [h.large,h.key.1])
  norm_num at w
  linarith [exp_one]

lemma center_tail (hl : K ≤ n+20000000) (hu : n ≤ K+10) :
    |poissonTail a n - 1/2| ≤ 1/10^10 := by
  have e : (K:ℝ) ≤ n+20000000 := by exact_mod_cast hl
  have f : (n:ℝ) ≤ K+10 := by exact_mod_cast hu
  have w := tail_half_near (M := 30000000) h.pa (k := n) (d := 10^20)
    (by norm_num) (by push_cast; linarith [h.large,h.key.1])
    (abs_le.mpr ⟨by linarith [h.key.2,h.high],by linarith [h.key.1]⟩)
  norm_num at w
  linarith [exp_one]

lemma Klarge : 20000000 ≤ K := by
  have y : (20000000:ℝ) ≤ K := by linarith [h.key.1,h.large]
  exact_mod_cast y

lemma volume_lower : 4999/10000 ≤ volume a K := by
  let j := K-10000005
  have k := h.Klarge
  have w := h.core_bound (n := j) (by unfold j;omega)
  linarith [(abs_le.mp (h.center_tail (n := j+1) (by unfold j;omega)
    (by unfold j;omega))).2,h.center_small (n := j) (by unfold j;omega)]

lemma volume_pos : 0 < volume a K := by linarith [h.volume_lower]
end Band

end Closing
end FinitePoissonSplitting
