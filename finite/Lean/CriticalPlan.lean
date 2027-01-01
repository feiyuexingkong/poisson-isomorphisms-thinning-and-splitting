module

public import CriticalPrices

@[expose] public section

/-! # The endpoint budget, including equality at the final row -/
open MeasureTheory Set Filter Function Real PoissonGroups
open scoped Topology
noncomputable section
namespace FinitePoissonSplitting
namespace Closing


open Roles
variable {a b : ℝ} {K R M i j : ℕ}

namespace Ready
variable (h : Ready a b K R M)
include h

lemma price_offset (hi : 0 < i) (hj : 0 < j) :
    Roles.price i (mass (a+b) i) (mass a i) (table a b K R M i 0) *
      table a b K R M i j ≤ table a b K R M i j + offset K (1/10 * mass a K) i j := by
  have w := h.table_nonneg i j
  rcases lt_trichotomy i K with e|e|e
  · rw [offset,ite_eq_right (show ¬(i=K ∧ j=2) by omega),
      ite_eq_right (show ¬(i=K+1 ∧ j=1) by omega),sub_zero,add_zero]
    exact mul_le_of_le_one_left w (h.row_price hi e)
  · subst i
    rw [offset,ite_eq_right (show ¬(K=K+1 ∧ j=1) by omega),sub_zero]
    by_cases x : j = 2
    · rw [ite_eq_left ⟨rfl,x⟩]
      have y := h.table_row K
      have m := (y.summable.le_tsum j (fun _ _ => h.table_nonneg _ _)).trans_eq y.tsum_eq
      linarith [mul_le_mul_of_nonneg_right h.last_price w]
    rw [ite_eq_right (show ¬(K=K ∧ j=2) by omega),h.last_cell (by omega) x,mul_zero,add_zero]
  rw [h.left_late e,Completion.off_price (by simp),zero_mul,
    offset,ite_eq_right (show ¬(i=K ∧ j=2) by omega)]
  split
  · next p =>
    rw [p.1,p.2]
    linarith [h.reserve_cell,mass_nonneg h.pa.le K]
  · linarith

lemma plan :
    Plan (mass (a+b)) (mass a) (mass b) (table a b K R M)
      (proportional (mass (a+b)) (mass a) (table a b K R M))
      (rightCredit (mass (a+b)) (table a b K R M)) := by
  have w := h.Klo
  apply make_plan h.law h.covered (K := K) (c := 1/10 * mass a K) (by omega)
  intro i j hi hj
  rw [costs,TableLaw.proportional_fee hj]
  by_cases m : i = 4
  · subst i
    simp only [fee,colEnd,rightCredit,ite_true]
    rw [offset,ite_eq_right (show ¬(4=K ∧ j=2) by omega),
      ite_eq_right (show ¬(4=K+1 ∧ j=1) by omega),sub_zero,add_zero]
    have g := h.small_price (i := 4) (by decide) (by norm_num;linarith [h.large])
      (table a b K R M 4 0)
    linarith [mul_le_mul_of_nonneg_right g (h.table_nonneg 4 j),h.fourth_fee hj]
  simp only [fee,rightCredit,ite_eq_right m,zero_div,add_zero]
  exact h.price_offset hi hj

lemma realize {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] (ν : Measure S)
    [IsProbabilityMeasure ν] [NullSingletonClass ν] : Admits ν a b := by
  obtain ⟨F,G,p⟩ := trial ν h.plan
  have w (x : ℝ) : mixture ν (mass x) = process ν x := by
    simp only [mixture,mass_eq,positions,process]
  obtain ⟨f,g⟩ := And.intro p.first p.second
  rw [w,w] at f g
  exact ⟨h.pa,h.pb,F,G,p.toPartitions,f,g⟩

end Ready

end Closing
end FinitePoissonSplitting
