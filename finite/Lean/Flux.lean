module

public import TailMoves
public import UniformTail

@[expose] public section

/-! # A perturbation preserving the two projections and the antidiagonal -/
open MeasureTheory Set Filter Function Real PoissonGroups
open scoped Topology
noncomputable section
namespace FinitePoissonSplitting
namespace Completion


def transfer (C d : ℕ → ℝ) (i : ℕ) : ℕ → ℝ
  | 0 => C i * d 0
  | j + 1 => C i * d (j+1) - C (i+1) * d j

variable {C d : ℕ → ℝ}

lemma startSum {u : ℝ} {f : ℕ → ℝ} (h : HasSum (fun i => f (i+1)) u) :
    HasSum f (f 0 + u) := by
  simpa [add_comm] using (hasSum_nat_add_iff (f := f) 1).mp h

lemma dropSum {u : ℝ} {f : ℕ → ℝ} (h : HasSum f u) :
    HasSum (fun i => f (i+1)) (u-f 0) := by
  apply (hasSum_nat_add_iff (f := f) 1).mpr
  simpa using h

lemma transfer_row (h : HasSum d 0) (i : ℕ) : HasSum (transfer C d i) 0 := by
  have e : HasSum (fun j => transfer C d i (j+1)) (C i * (0-d 0) - C (i+1) * 0) :=
    ((dropSum h).mul_left _).sub (h.mul_left _)
  simpa only [transfer,mul_zero,sub_zero,zero_sub,mul_neg,add_neg_cancel] using startSum e

lemma transfer_col (h : HasSum C 0) (z : C 0 = 0) (j : ℕ) :
    HasSum (fun i => transfer C d i j) 0 := by
  have w := dropSum h
  rw [z,sub_zero] at w
  cases j with
  | zero => simpa only [zero_mul,transfer] using h.mul_right (d 0)
  | succ j =>
    simpa only [zero_mul,sub_zero,transfer] using (h.mul_right (d (j+1))).sub (w.mul_right (d j))

lemma transfer_diag (z : C 0 = 0) (n : ℕ) : diag (transfer C d) n = 0 := by
  let f (j : ℕ) := C (n-j) * d j
  rw [← diag_flip,diag,Finset.sum_range_succ']
  have e : (∑ j ∈ Finset.range n, transfer C d (n-(j+1)) (j+1)) =
      ∑ j ∈ Finset.range n, (f (j+1)-f j) := by
    apply Finset.sum_congr rfl
    intro j hj
    have h := Finset.mem_range.mp hj
    rw [transfer,show n-(j+1)+1=n-j by omega]
  rw [e,Finset.sum_range_sub]
  simp [f,transfer,z]

lemma expTail_scaled (a : ℝ) (k : ℕ) : exp a * poissonTail a k = expTail a k := by
  rw [poissonTail,expTail,← tsum_mul_left]
  apply tsum_congr
  intro i
  rw [mass_eq,← mul_assoc,← exp_add,add_neg_cancel,exp_zero,one_mul]

lemma expTail_summable {a : ℝ} (ha : 0 ≤ a) : Summable (expTail a) := by
  simpa only [expTail_scaled] using (poissonTail_summable ha).mul_left (exp a)

lemma expTerm_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (j : ℕ) :
    expTerm a j ≤ expTerm b j := by
  unfold expTerm
  gcongr

end Completion
end FinitePoissonSplitting
