module

public import FixedRates

@[expose] public section

/-! # Lower cells specified on the input coordinate and their crossings -/
open MeasureTheory Set Filter Function Real PoissonGroups
open scoped Topology
noncomputable section
namespace FinitePoissonSplitting
namespace Closing


def free (a b : ℝ) (K R M : ℕ) : Table :=
  fun i j => rate a b K R M j * core a K (i+j)

def line (a b : ℝ) (K R M i : ℕ) :=
  ∑ j ∈ Finset.range (M+1), rate a b K R M j * relative a K i j

def across (a b : ℝ) (K R M i : ℕ) :=
  ∑ j ∈ Finset.range (M+1), rate a b K R M j *
     ∑ k ∈ Finset.range j, relative a K i (k+1)

variable {a b : ℝ} {K R M i j n : ℕ}

lemma rate_off (a b : ℝ) (K R : ℕ) (hm : 3 ≤ M) (hj : M < j) :
    rate a b K R M j = 0 := by simp [rate,show j≠1 by omega,hj.not_ge]

namespace Ready
variable (h : Ready a b K R M)
include h

lemma core_initial (hi : i ≤ M) : core a K i = 0 := by
  have v : (i:ℝ) ≤ M := by exact_mod_cast hi
  simp [core,ramp_zero h.pa K (n := i) (by linarith [h.mhi,h.pa])]

lemma free_pos (i j : ℕ) : 0 ≤ free a b K R M i j :=
  mul_nonneg (h.rate_ge _) (core_ge h.pa.le _ _)

lemma free_row (i : ℕ) :
    HasSum (free a b K R M i) (line a b K R M i * mass a i) := by
  have w : HasSum (free a b K R M i) (∑ j ∈ Finset.range (M+1),free a b K R M i j) := by
    apply hasSum_sum_of_ne_finset_zero
    intro j hj
    have e := mt Finset.mem_range.mpr hj
    rw [free,rate_off a b K R h.Mthree (by omega),zero_mul]
  simpa only [line,Finset.sum_mul,mul_assoc,relative_mul h.pa,free] using w

lemma free_col (j : ℕ) :
    HasSum (fun i => free a b K R M i j) (rate a b K R M j * volume a K) := by
  by_cases e : M < j
  · simp [free,rate_off a b K R h.Mthree e,hasSum_zero]
  have c : HasSum (fun i => core a K (i+j)) (volume a K) := by
    rw [hasSum_nat_add_iff,Finset.sum_eq_zero (fun i hi => h.core_initial
      (i := i) (by have := Finset.mem_range.mp hi;omega)),add_zero]
    exact core_sum h.pa.le K
  exact c.mul_left _

lemma free_diag (n : ℕ) : diag (free a b K R M) n =
    ∑ j ∈ Finset.range (M+1), rate a b K R M j * core a K n := by
  rw [← diag_flip,diag]
  have e : (∑ i ∈ Finset.range (n+1),free a b K R M (n-i) i) =
      ∑ i ∈ Finset.range (n+1), rate a b K R M i * core a K n := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [free,Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
  rw [e]
  by_cases w : n ≤ M
  · simp [h.core_initial w]
  symm
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro i hi hni
  have f := mt Finset.mem_range.mpr hni
  rw [rate_off _ _ _ _ h.Mthree (by omega),zero_mul]

lemma free_singles :
    HasSum (fun i => free a b K R M i 1) (V a b) := by
  have w := h.free_col 1
  rwa [rate,ite_eq_left rfl,div_mul_cancel₀ _ h.volume_pos.ne'] at w

lemma residual_cols (hj : 4 ≤ j) :
    HasSum (fun i => free a b K R M i j + far a b K R M i j) (mass b j) := by
  have e := (h.free_col j).add (h.far_col (j := j) (by omega))
  rw [rate,ite_eq_right (show j≠1 by omega),high] at e
  rcases le_or_gt j M with u|u
  · rw [ite_eq_left ⟨hj,u⟩,ite_eq_right u.not_gt,add_zero,
      div_mul_cancel₀ _ h.volume_pos.ne',sub_add_cancel] at e
    exact e
  rw [ite_eq_left u,ite_eq_right (show ¬ (4 ≤ j ∧ j ≤ M) by omega),
    h.match_empty u,zero_mul,zero_add,zero_add] at e
  exact e

end Ready

end Closing
end FinitePoissonSplitting
