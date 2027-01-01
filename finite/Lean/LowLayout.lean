module

public import ArmTable
public import MassLaws

@[expose] public section

/-! # Middle sizes with no even-even cell above the fifth layer -/
open Real Set PoissonGroups
noncomputable section
namespace FinitePoissonSplitting
namespace Minimum
open Arms

def h (n : ℕ) := (n+1)/2 + if n % 4 = 0 then 1 else 0
def g (n : ℕ) := n - h n

lemma left_min (n : ℕ) (hn : 5 < n) : 3 ≤ h n := by
  unfold h
  split <;> omega

lemma right_min (n : ℕ) (hn : 5 < n) : 3 ≤ g n := by
  unfold g h
  split <;> omega

def L : Layout where
  cut := 5
  h := h
  g := g
  low := by decide
  left n hn := (le_trans (by decide : 2 ≤ 3) (left_min n hn))
  right n hn := (le_trans (by decide : 2 ≤ 3) (right_min n hn))
  counts n hn := by unfold g h; split <;> omega

lemma parity (n : ℕ) (hn : 5 < n) (e : h n % 2 = 0) : g n % 2 ≠ 0 := by
  intro u
  have v : h n + g n = n := L.counts _ hn
  have w : n % 2 = 0 := by omega
  have s : (n+1)/2 = n/2 := by omega
  unfold h at e
  rw [s] at e
  split at e <;> omega

lemma no_even (a b : ℝ) (z : ℕ → ℝ) (i j : ℕ) :
    evenTable (table L a b z) i j = 0 := by
  rw [evenTable,eps,eps]
  split_ifs
  · next ei ej =>
    have w : ¬ (L.cut < i+j ∧ L.h (i+j) = i) := by
      rintro ⟨d,e⟩
      have q := L.counts _ d
      have u : L.g (i+j) % 2 ≠ 0 := parity _ d (by change L.h _ % 2 = 0; rwa [e])
      omega
    rw [table,wing,wing,Arms.center,part,ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_right w]
    norm_num
  all_goals simp

lemma spread_h {i : ℕ} (hi : i ≤ 4) (z : ℕ → ℝ) :
    spread L.cut L.h i z = (if i = 3 then z 6 else if i = 4 then z 7 else 0) := by
  rw [spread,tsum_eq_sum (s := Finset.range 8)]
  · interval_cases i <;> norm_num [Finset.sum_range_succ,part,L,h]
  · intro n hn
    rw [Finset.mem_range] at hn
    apply ite_eq_right
    simp only [L,h]
    split <;> omega

lemma spread_g {j : ℕ} (hj : j ≤ 4) (z : ℕ → ℝ) :
    spread L.cut L.g j z =
    (if j = 3 then z 6 + z 7 + z 8 else if j = 4 then z 9 else 0) := by
  rw [spread,tsum_eq_sum (s := Finset.range 10)]
  · interval_cases j <;> norm_num [Finset.sum_range_succ,part,L,g,h]
  · intro n hn
    rw [Finset.mem_range] at hn
    apply ite_eq_right
    simp only [L,g,h]
    split <;> omega

lemma low {i j : ℕ} (h : i+j ≤ 5) (a b : ℝ) (z : ℕ → ℝ) : table L a b z i j = 0 :=
  zero_low _ _ _ h

end Minimum
end FinitePoissonSplitting
