module

public import ThreeBudget
public import LargeSplit

@[expose] public section

/-!
# A deterministic construction down to rate three

It covers a fixed two-sided neighborhood of the diagonal. The proof
combines a single six-cell correction with the two infinite tail moves.
-/
open Real Set MeasureTheory IIDCloud PoissonGroups
noncomputable section
namespace FinitePoissonSplitting

variable {S : Type*} [MeasurableSpace S] (ν : Measure S)
  [IsProbabilityMeasure ν] [NullSingletonClass ν] [StandardBorelSpace S]
  {a b α t : ℝ} {m : ℕ}

theorem budget_admits (ha : 0 < a) (hb : 0 < b) (hm : 1 ≤ m) (T : BudgetPlan a b m) :
    Admits ν a b := by
  obtain ⟨F,H,w⟩ := budget_split ν (G := ∅) (by simp) (fun n _ => ⟨plainCode ν n⟩)
    hm ha hb T
  exact admits_of_block ha hb w

theorem comparable_split (h : ComparableRates a b) : Admits ν a b := by
  rcases le_total b a with o|o
  · exact budget_admits ν h.pos h.flip.pos le_rfl (threePlan h o)
  · exact (budget_admits ν h.flip.pos h.pos le_rfl (threePlan h.flip o)).swap

theorem diagonal_three (h : 3 ≤ a) : Feasible a a :=
  comparable_split uniformInterval ⟨h,h,by linarith,by linarith⟩

theorem comparable_split_maps (h : ComparableRates a b) :
    ∃ A B : Cloud unitInterval → Cloud unitInterval, Partitions A B ∧
      (process uniformInterval (a+b)).map A = process uniformInterval a ∧
      (process uniformInterval (a+b)).map B = process uniformInterval b :=
  (comparable_split uniformInterval h).2.2

theorem near_three (l : 1/2 ≤ α) (u : α ≤ 1001/2001) (total : 6003/1000 ≤ t) :
    Feasible (α*t) ((1-α)*t) := by
  have pt : 0 < t := by linarith
  have lo := mul_le_mul_of_nonneg_right l pt.le
  have hi := mul_le_mul_of_nonneg_right u pt.le
  exact comparable_split uniformInterval ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem every_total_from_six (h : 6 ≤ t) : ∃ a b : ℝ, a+b = t ∧ Feasible a b :=
  ⟨t/2,t/2,by ring,diagonal_three (by linarith)⟩

end FinitePoissonSplitting
