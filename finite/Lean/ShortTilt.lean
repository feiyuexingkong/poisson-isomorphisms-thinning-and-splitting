module

public import Flux
public import ThreeMoves

@[expose] public section

/-! # Clearing the short axis above the larger of nine and its mean -/
open MeasureTheory Set Filter Function Real PoissonGroups
open scoped Topology
noncomputable section
namespace FinitePoissonSplitting
namespace Completion


def limited (b : ℝ) (i : ℕ) := if max b 9 < (i:ℝ) then expTail b i else 0
def change (b : ℝ) (i : ℕ) := limited b (i+1) - limited b i
def stepTwo : ℕ → ℝ
  | 0 => 1
  | 1 => -1
  | _+2 => 0

def short (b : ℝ) := transfer (change b) stepTwo
variable {a b : ℝ} {i j : ℕ}

lemma limited_small (b : ℝ) (hi : i ≤ 9) : limited b i = 0 := by
  have h : (i:ℝ) ≤ 9 := by exact_mod_cast hi
  exact ite_eq_right (not_lt.mpr (h.trans (le_max_right ..)))

lemma limited_positive (hb : 0 ≤ b) (i : ℕ) : 0 ≤ limited b i := by
  unfold limited
  split
  · exact expTail_nonneg hb _
  · exact le_rfl

lemma change_sum (hb : 0 ≤ b) : HasSum (change b) 0 := by
  have w : Summable (limited b) :=
    Summable.of_nonneg_of_le (limited_positive hb) (fun i => by
      unfold limited; split
      · exact le_rfl
      · exact expTail_nonneg hb _) (expTail_summable hb)
  have h := (dropSum w.hasSum).sub w.hasSum
  rw [limited_small b (by decide),sub_zero,sub_self] at h
  exact h

lemma stepTwo_sum : HasSum stepTwo 0 := by
  have e : HasSum stepTwo (∑ i ∈ Finset.range 2, stepTwo i) := by
    apply hasSum_sum_of_ne_finset_zero
    intro i hi
    have h : 2 ≤ i := not_lt.mp (mt Finset.mem_range.mpr hi)
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_comm]
    rfl
  simpa [Finset.sum_range_succ,stepTwo] using e

lemma change_zero (b : ℝ) : change b 0 = 0 := by
  rw [change,limited_small b (by decide),limited_small b (by decide),sub_zero]

lemma short_left (b : ℝ) (hi : i ≤ 7) (j : ℕ) : short b i j = 0 := by
  have z : change b i = 0 := by
    rw [change,limited_small b (by omega),limited_small b (by omega),sub_zero]
  have u : change b (i+1) = 0 := by
    rw [change,limited_small b (by omega),limited_small b (by omega),sub_zero]
  cases j <;> simp [short,transfer,z,u]

lemma short_right (b : ℝ) (i : ℕ) (hj : 3 ≤ j) : short b i j = 0 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [Nat.add_comm]
  simp [short,transfer,stepTwo]

lemma short_axis (hi : max b 9 < (i:ℝ)) : short b i 0 = -expTerm b i := by
  have v : max b 9 < ((i+1:ℕ):ℝ) := by push_cast; linarith
  rw [short,transfer,stepTwo,change,limited,limited,ite_eq_left hi,ite_eq_left v,expTail_step b i]
  ring

lemma short_one (b : ℝ) (i : ℕ) :
    short b i 1 = limited b i - limited b (i+2) := by
  rw [short,transfer,stepTwo,stepTwo,change,change]
  ring

lemma short_two (b : ℝ) (i : ℕ) :
    short b i 2 = limited b (i+2) - limited b (i+1) := by
  rw [short,transfer,stepTwo,stepTwo,change,change]
  ring

end Completion
end FinitePoissonSplitting
