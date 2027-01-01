module

public import MidSigns
public import TiltLayers

@[expose] public section

/-! # Nonnegativity and exact reserves for two trials of a triple -/
open Real PoissonGroups
noncomputable section
namespace FinitePoissonSplitting
namespace Mid

open Trial

def reserve (t : ℝ) : ℕ → ℝ
  | 4 => 18/25*expTerm t 3
  | 5 => 7/25*expTerm t 3
  | _ => 0

variable {t : ℝ}

lemma reserve_sum (t : ℝ) : HasSum (reserve t) (expTerm t 3) := by
  have v : HasSum (reserve t) (∑ i ∈ Finset.range 6, reserve t i) := by
    refine hasSum_sum_of_ne_finset_zero ?_
    intro i hi
    rw [Finset.mem_range] at hi
    unfold reserve
    split <;> first | rfl | omega
  convert v using 1
  norm_num [Finset.sum_range_succ,reserve]
  ring

lemma one_two (t : ℝ) : table t 1 2 + u t = free t := by
  obtain ⟨_,_,_,_,_,_,a,b,c⟩ := axes t
  have e := diagonal t 3
  norm_num [diag,Finset.sum_range_succ,a,b,c] at e
  unfold free
  linarith

namespace Segment
variable (h : Segment t)
include h

lemma fp : 0 < free t := by linarith [h.twelve,h.vp,h.up,one_two t]

lemma frac : 0 < d t / expTerm t 3 ∧ d t / expTerm t 3 < 1 :=
  ⟨div_pos h.dp (h.ppos _),(div_lt_one (h.ppos _)).mpr (sub_pos.mp h.fp)⟩

set_option maxHeartbeats 1800000 in
lemma inner (i j : ℕ) (hi : i ≤ 5) (hj : j ≤ 5) : 0 ≤ table t i j := by
  obtain ⟨c₀,c₁,c₂,c₃,c₄,c₅,c₆,c₇,c₈⟩ := axes t
  have r : 0 ≤ table t 1 2 := by linarith [h.twelve,h.vp]
  have p : 0 ≤ table t 3 1 := by linarith [h.thirtyone,h.fp]
  have q : 0 ≤ table t 3 2 := by linarith [h.thirtytwo,h.fp]
  have s : 0 ≤ table t 2 3 := by
    simp only [table,change,patch]
    unfold g
    linarith [h.1]
  have y : 0 ≤ table t 4 4 := by
    simp only [table,change,patch,bare,Lower.adjust]
    have l := h.apos
    have u := h.bpos
    norm_num [expTerm,Nat.factorial]
    ring_nf
    positivity
  have z : 0 ≤ table t 4 5 := by
    simp only [table,change,patch,bare,Lower.adjust]
    have l := h.apos
    have u := h.bpos
    norm_num [expTerm,Nat.factorial]
    ring_nf
    positivity
  have w : 0 ≤ table t 5 5 := by
    simp only [table,change,patch,bare,Lower.adjust]
    have l := h.apos
    have u := h.bpos
    norm_num [expTerm,Nat.factorial]
    positivity
  have l₄ := high_axes t (show 4 ≤ 4 by decide)
  have l₅ := high_axes t (show 4 ≤ 5 by decide)
  have facts : 0 ≤ u t ∧ 0 ≤ v t ∧ 0 ≤ d t ∧ 0 ≤ expTerm t 2 :=
    ⟨h.up.le,h.vp.le,h.dp.le,(h.ppos _).le⟩
  have m₁ := h.thirteen
  have m₂ := h.fourteen
  have m₃ := h.fifteen
  have m₄ := h.twentytwo
  have m₅ := h.twentyfour
  have m₆ := h.fortyone
  have m₇ := h.fortytwo
  have m₈ := h.fiftyone
  have m₉ := h.fiftytwo
  interval_cases i <;> interval_cases j <;> first
    | assumption
    | solve | norm_num [c₀,c₁,c₂,c₃,c₄,c₅,c₆,c₇,c₈,l₄.1,l₄.2,l₅.1,l₅.2,
        facts.1,facts.2.1,facts.2.2.1,facts.2.2.2]
    | simp [table,change,patch]

lemma nonneg (i j : ℕ) : 0 ≤ table t i j := by
  by_cases l : 5 < i
  · rw [highL _ l]
    exact high_pos h.bl h.apos h.au l _
  by_cases r : 5 < j
  · rw [highR _ _ r]
    exact high_pos (by linarith [h.al]) h.bpos (by linarith [h.bu]) r _
  exact h.inner _ _ (not_lt.mp l) (not_lt.mp r)

lemma mass (n : ℕ) : ConstantMass (expTerm t n) (slice (table t) n) :=
  ⟨h.ppos n,fun _ => h.nonneg _ _,((initial_terminal n).fold _).trans (diagonal _ _)⟩

theorem margins : Margins (a t) (b t) (table t) :=
  ⟨h.apos,h.bpos,h.nonneg,h.row,h.col⟩

lemma capacity (n : ℕ) : 0 ≤ reserve t n ∧ reserve t n ≤ expTerm t n := by
  have p := h.ppos 3
  have e := h.ppos 4
  have u := expTerm_succ t 3
  have v := expTerm_succ t 4
  norm_num at u v
  have w := mul_le_mul_of_nonneg_right h.1 p.le
  have z := mul_le_mul_of_nonneg_right h.1 e.le
  unfold reserve
  split
  · constructor <;> linarith
  · constructor <;> linarith
  exact ⟨le_rfl,(h.ppos _).le⟩

lemma success (n : ℕ) :
    reserve t n * (1 - d t / expTerm t 3) ≤ table t 3 (n-3) := by
  have r : expTerm t 3 * (1 - d t / expTerm t 3) = free t := by
    rw [mul_sub,mul_one,mul_div_cancel₀ _ (h.ppos _).ne',free]
  unfold reserve
  split
  · rw [mul_assoc,r]
    exact sub_nonneg.mp h.thirtyone
  · rw [mul_assoc,r]
    exact sub_nonneg.mp h.thirtytwo
  rw [zero_mul]
  exact h.nonneg _ _

end Segment

end Mid
end FinitePoissonSplitting
