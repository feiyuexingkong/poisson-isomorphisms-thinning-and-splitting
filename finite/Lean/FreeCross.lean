module

public import FreeTable

@[expose] public section

/-! # Exact local equations for the fixed part of the lower table -/
open MeasureTheory Set Filter Function Real PoissonGroups
open scoped Topology
noncomputable section
namespace FinitePoissonSplitting
namespace Closing


variable {a b : ℝ} {K R M i j : ℕ}

namespace Ready
variable (h : Ready a b K R M)
include h

lemma line_eq (i : ℕ) : line a b K R M i * mass a i =
    ∑ j ∈ Finset.range (M+1), rate a b K R M j * core a K (i+j) := by
  simp only [line,Finset.sum_mul,mul_assoc,relative_mul h.pa]

lemma across_eq (i : ℕ) : across a b K R M i * mass a i =
    ∑ j ∈ Finset.range (M+1), rate a b K R M j *
      ∑ k ∈ Finset.range j, core a K (i+(k+1)) := by
  simp only [across,Finset.sum_mul,mul_assoc,relative_mul h.pa]

lemma free_step (i : ℕ) :
    across a b K R M (i+1) * mass a (i+1) - across a b K R M i * mass a i =
    line a b K R M (i+1) * mass a (i+1) - diag (free a b K R M) (i+1) := by
  rw [h.across_eq,h.across_eq,h.line_eq,h.free_diag,← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [← mul_sub,← mul_sub,← Finset.sum_sub_distrib]
  have e := Finset.sum_range_sub (fun k => core a K (i+1+k)) j
  simp only [Nat.add_zero] at e
  rw [← e]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [show i+1+(k+1)=i+1+k+1 by omega,show i+(k+1)=i+1+k by omega]

lemma across_small (hi : (i:ℝ) ≤ 997/1000*a) : across a b K R M i = 0 := by
  apply Finset.sum_eq_zero
  intro j hj
  have e := Finset.mem_range.mp hj
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero ?_)
  intro k hk
  exact h.relative_zero hi (by have := Finset.mem_range.mp hk;omega)

lemma line_small (hi : (i:ℝ) ≤ 997/1000*a) : line a b K R M i = 0 := by
  apply Finset.sum_eq_zero
  intro j hj
  exact mul_eq_zero_of_right _ (h.relative_zero hi (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))

lemma relative_off (hi : K ≤ i+5) (j : ℕ) : relative a K i j = 0 := by
  rw [relative,core,ramp_off h.pa (show K ≤ i+j+5 by omega),mul_zero,zero_div]

lemma line_off (hi : K ≤ i+5) : line a b K R M i = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  rw [h.relative_off hi j,mul_zero]

lemma across_off (hi : K ≤ i+5) : across a b K R M i = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  rw [Finset.sum_eq_zero (fun k _ => h.relative_off hi (k+1)),mul_zero]

lemma diag_off (hi : K ≤ i+5) : diag (free a b K R M) i = 0 := by
  rw [h.free_diag]
  simp [core,ramp_off h.pa hi]

end Ready

end Closing
end FinitePoissonSplitting
