module

public import FindRamp
public import ShortBound
public import TrialCost

@[expose] public section

/-! # The three projections for the off-critical table -/
open MeasureTheory Set Filter Function Real PoissonGroups
open scoped Topology
noncomputable section
namespace FinitePoissonSplitting
namespace Completion


open Roles

def target (a b : ℝ) (i : ℕ) := exp b * expTerm a i
def away (a b t : ℝ) (s : ℕ → ℝ) : Table :=
  fun i j => expTerm a i * expTerm b j + tilt a t s i j + short b j i + tripleMove b i j

variable {a b t ε : ℝ} {s : ℕ → ℝ} {i j : ℕ}

lemma Profile.away_law (p : Profile a ε s) (d : Distance t b ε)
    (ha : 100 ≤ a) (hab : b ≤ a) :
    TableLaw (expTerm (a+b)) (target a b) (target b a) (away a b t s) := by
  have f : 1 ≤ b := by linarith [d.lower]
  have hb : 0 < b := by linarith
  have z : current a s 0 = 0 := p.current_low (by decide)
  have y := change_zero b
  refine ⟨expTerm_summable _,(expTerm_summable a).mul_left _,
    (expTerm_summable b).mul_left _,?_,?_,?_,?_,Or.inr ?_⟩
  · intro i j
    unfold away
    by_cases u : 3 < i
    · rw [triple_left b u,short_right b j (by omega),add_zero,add_zero]
      exact p.tilt_nonneg (by linarith) d i j
    rw [p.tilt_zero (by omega),add_zero]
    by_cases v : 3 < j
    · rw [triple_right b i v,add_zero,mul_comm]
      exact short_nonneg ha hb hab j i
    rw [short_left b (by omega),add_zero]
    exact triple_nonneg ha f hab i j
  · intro i
    have h := ((((expTerm_hasSum b).mul_left (expTerm a i)).add
      (transfer_row (C := current a s) (pivot_zero d.root) i)).add
      (transfer_col (d := stepTwo) (change_sum hb.le) y i)).add (triple_row b i)
    rw [add_zero,add_zero,add_zero,mul_comm (expTerm a i)] at h
    exact h

  · intro j
    have h := ((((expTerm_hasSum a).mul_right (expTerm b j)).add
      (transfer_col (d := pivot t) p.current_sum z j)).add
      (transfer_row (C := change b) stepTwo_sum j)).add (triple_col b j)
    rw [add_zero,add_zero,add_zero] at h
    exact h
  · intro n
    unfold away tilt short
    rw [diag_add,diag_add,diag_add,diag_flip (transfer (change b) stepTwo),
      transfer_diag z,transfer_diag y,triple_diag,add_zero,add_zero,add_zero]
    exact expTerm_add _ _ _
  · simp [away,p.tilt_zero (i := 1) (by decide),short_left b (i := 0) (by decide),tripleMove]

lemma away_row (hb : 0 < b) (hi : 2 ≤ i) :
    away a b t s i 0 ≤ expTerm a i * (1+s i) := by
  rw [away,short_left b (by decide),tilt,transfer,pivot,current,expTerm_zero]
  have e : tripleMove b i 0 ≤ 0 := by
    unfold tripleMove
    split <;> linarith
  linarith

lemma Profile.away_right (p : Profile a ε s) (hj : max b 9 < (j:ℝ)) :
    away a b t s 0 j = 0 := by
  have h : 3 < j := by
    have k : (3:ℝ) < j := by linarith [le_max_right b 9]
    exact_mod_cast k
  rw [away,p.tilt_zero (by omega),triple_right b 0 h,short_axis hj,expTerm_zero]
  ring

lemma Profile.away_last (p : Profile a ε s) (ha : 100 ≤ a) (hi : a ≤ (i:ℝ)+1) :
    away a b t s i 0 = 0 := by
  have h : 3 < i := by
    have k : (3:ℝ) < i := by linarith
    exact_mod_cast k
  rw [away,triple_left b h,short_left b (by decide),tilt,transfer,pivot,current,p.tail i hi,expTerm_zero]
  ring

end Completion
end FinitePoissonSplitting
