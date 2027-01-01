module

public import Flux

@[expose] public section

/-! # A fixed signed perturbation at the threshold equation -/
open MeasureTheory Set Filter Function Real PoissonGroups
open scoped Topology
noncomputable section
namespace FinitePoissonSplitting
namespace Completion


def pivot (t : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 1-t
  | j+2 => - expTail t (j+2+1)

variable {t b ε : ℝ}

structure Distance (t b ε : ℝ) : Prop where
  root : ThresholdRoot t
  pos : 0 < ε
  small : ε ≤ 1/100
  gap : (1+6*ε)*t ≤ b

lemma Distance.lower (h : Distance t b ε) : 5/4 < b := by
  linarith [h.root.bounds.1,mul_pos h.pos h.root.pos,h.gap]

lemma tail_second (p : ThresholdRoot t) :
    HasSum (fun j : ℕ => expTail t (j+2+1)) (2-t) := by
  have h := (poissonTail_hasSum p.pos.le 2).mul_left (exp t)
  simp only [expTail_scaled] at h
  have e := congrArg (fun x => x * exp t) p.zero
  rw [thresholdFn_sign,zero_mul] at e
  have f : exp t * excess t 2 = 2-t := by
    rw [excess,mul_sub,mul_left_comm (exp _),expTail_scaled,
      mul_left_comm (exp _),expTail_scaled]
    have c : expTail t 0 = exp t := by simp [← expTail_scaled]
    rw [expTail_step t 0,expTail_step t 1,expTail_step t 2] at c
    rw [expTail_step t 2]
    norm_num [expTerm,Nat.factorial] at c ⊢
    linear_combination (t-2)*c + 2*e
  rwa [f] at h

lemma pivot_zero (p : ThresholdRoot t) : HasSum (pivot t) 0 := by
  have e : HasSum (fun j => pivot t (j+2)) (-(2-t)) := (tail_second p).neg
  have w := (hasSum_nat_add_iff (f := pivot t) 2).mp e
  rwa [show -(2-t) + (∑ i ∈ Finset.range 2, pivot t i) = 0 by
        norm_num [Finset.sum_range_succ,pivot]; ring] at w

lemma pivot_neg (p : ThresholdRoot t) (j : ℕ) : pivot t (j+1) ≤ 0 := by
  cases j with
  | zero => rw [pivot]; linarith [p.bounds.1]
  | succ j => exact neg_nonpos.mpr (expTail_nonneg p.pos.le _)

lemma Distance.room (h : Distance t b ε) (j : ℕ) :
    (1+6*ε) * expTerm t (j+1) ≤ expTerm b (j+1) := by
  have ht := h.root.pos
  have l : t ≤ b := by linarith [h.gap,mul_pos ht h.pos]
  apply (mul_le_mul_iff_right₀ (show 0 < (j:ℝ)+1 by positivity)).mp
  rw [mul_left_comm,expTerm_succ,expTerm_succ,← mul_assoc]
  exact mul_le_mul h.gap (expTerm_mono ht.le l _) (expTerm_nonneg ht.le j)
    (by linarith [h.lower])

lemma pivot_load (p : ThresholdRoot t) (j : ℕ) :
    |pivot t (j+2) - pivot t (j+1)| ≤ expTerm t (j+2) ∧
    |pivot t (j+1)| ≤ 5 * expTerm t (j+2) := by
  cases j with
  | zero =>
    have e := tail_second p
    have w := (e.summable.le_tsum 0 (fun _ _ => expTail_nonneg p.pos.le _)).trans_eq e.tsum_eq
    have u : 0 ≤ expTail t 3 := expTail_nonneg p.pos.le _
    norm_num [pivot,expTerm,Nat.factorial,abs_le] at w ⊢
    obtain ⟨l,r⟩ := p.bounds
    constructor <;> constructor <;> nlinarith
  | succ j =>
    have u : t ≤ ((j+3 : ℕ) : ℝ) := by push_cast; linarith [p.bounds.2, Nat.cast_nonneg (α := ℝ) j]
    have v : 2 * √t + 1 ≤ 5 := by nlinarith [sq_sqrt p.pos.le,p.bounds.2]
    change |-expTail t (j+3+1) - -expTail t (j+3)| ≤ expTerm t (j+3) ∧
      |-expTail t (j+3)| ≤ 5*expTerm t (j+3)
    constructor
    · rw [expTail_step t (j+3),show -expTail t (j+3+1) -
         -(expTerm t (j+3) + expTail t (j+3+1)) = expTerm t (j+3) by ring,
         abs_of_nonneg (expTerm_nonneg p.pos.le _)]
    · rw [abs_neg,abs_of_nonneg (expTail_nonneg p.pos.le _)]
      exact (expTail_bound p.pos u).trans
        (mul_le_mul_of_nonneg_right v (expTerm_nonneg p.pos.le _))

end Completion
end FinitePoissonSplitting
