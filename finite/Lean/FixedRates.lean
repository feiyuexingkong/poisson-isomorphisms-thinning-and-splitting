module

public import ShiftedCore

@[expose] public section

/-! # Mass assigned to free singletons and to columns at least four -/
open MeasureTheory Set Filter Function Real PoissonGroups
open scoped Topology
noncomputable section
namespace FinitePoissonSplitting
namespace Closing


structure Ready (a b : ℝ) (K R M : ℕ) : Prop extends TailData a b K R M where
  remaining : 0 ≤ V a b
  small : V a b ≤ 1/100000

def rate (a b : ℝ) (K R M j : ℕ) :=
  if j = 1 then V a b / volume a K
  else if 4 ≤ j ∧ j ≤ M then (mass b j - matchMass a b K R M j) / volume a K else 0

def costTerm (b : ℝ) (j : ℕ) := (201/100) * mass b j * j * rise j
def costFrom (b : ℝ) (j : ℕ) := costTerm b (max 4 j)
def budget (a b : ℝ) (K R M j : ℕ) := rate a b K R M j * j * rise j

variable {a b : ℝ} {K R M i j : ℕ}

namespace Ready
variable (h : Ready a b K R M)
include h

lemma rate_single : rate a b K R M 1 ≤ 1/10000 := by
  rw [rate,ite_eq_left rfl,div_le_iff₀ h.volume_pos]
  linarith [h.small,h.volume_lower]

lemma rate_ge (j : ℕ) : 0 ≤ rate a b K R M j := by
  unfold rate
  split
  · exact div_nonneg h.remaining h.volume_pos.le
  split
  · next e =>
    exact div_nonneg (sub_nonneg.mpr (by linarith [h.match_control (show 3 ≤ j by omega) e.2,mass_nonneg h.pb.le j])) h.volume_pos.le
  · exact le_rfl

lemma rate_large (hj : 4 ≤ j) :
    rate a b K R M j ≤ 201/100 * mass b j := by
  rw [rate,ite_eq_right (show j ≠ 1 by omega)]
  split
  · rw [div_le_iff₀ h.volume_pos]
    linarith [h.match_nonneg (show 3 ≤ j by omega),mass_nonneg h.pb.le j,
      mul_le_mul_of_nonneg_left h.volume_lower (mass_nonneg h.pb.le j)]
  · exact mul_nonneg (by norm_num) (mass_nonneg h.pb.le _)

lemma budget_pos (j : ℕ) : 0 ≤ budget a b K R M j :=
  mul_nonneg (mul_nonneg (h.rate_ge _) (Nat.cast_nonneg _)) (rise_pos _).le

lemma costTerm_next (hj : 4 ≤ j) : 3 * costTerm b (j+1) ≤ costTerm b j := by
  have e : (4:ℝ) ≤ j := by exact_mod_cast hj
  rw [costTerm,costTerm,Nat.cast_add_one,rise,rise,pow_succ]
  have p := mass_succ b j
  have r : 0 ≤ mass b j * (101/100)^j :=
    mul_nonneg (mass_nonneg h.pb.le _) (rise_pos j).le
  have q : 3*b*(101/100) ≤ (j:ℝ) := by linarith [h.high]
  linarith [mul_le_mul_of_nonneg_right q r,congrArg (fun x => (101/100)^j*x) p]

lemma telescope (j : ℕ) :
    budget a b K R M j ≤ 3/2*(costFrom b j - costFrom b (j+1))
      + (if j = 1 then 1/1000 else 0) := by
  by_cases u : 4 ≤ j
  · rw [costFrom,costFrom,max_eq_right u,max_eq_right (show 4 ≤ j+1 by omega),
      ite_eq_right (show j ≠ 1 by omega),add_zero]
    have e : budget a b K R M j ≤ costTerm b j :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h.rate_large u)
        (Nat.cast_nonneg _)) (rise_pos j).le
    linarith [h.costTerm_next u]
  rw [costFrom,costFrom,max_eq_left (show j ≤ 4 by omega),
    max_eq_left (show j+1 ≤ 4 by omega),sub_self,mul_zero,zero_add]
  by_cases w : j = 1
  · subst j
    norm_num [budget,rise]
    linarith [h.rate_single]
  rw [budget,rate,ite_eq_right w,ite_eq_right (show ¬ (4 ≤ j ∧ j ≤ M) by omega),
    zero_mul,zero_mul,ite_eq_right w]

lemma budget_sum :
    (∑ j ∈ Finset.range (M+1), budget a b K R M j) ≤ 42/100 := by
  have w := Finset.sum_le_sum (s := Finset.range (M+1)) (fun j _ => h.telescope j)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_range_sub',Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_range.mpr (show 1 < M+1 by have := h.Mthree;omega))] at w
  have q : 0 ≤ costFrom b (M+1) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (mass_nonneg h.pb.le _))
      (Nat.cast_nonneg _)) (rise_pos _).le
  have y : costFrom b 0 ≤ 278/1000 := by
    norm_num [costFrom,costTerm,rise]
    linarith [h.fourth]
  linarith

end Ready

end Closing
end FinitePoissonSplitting
