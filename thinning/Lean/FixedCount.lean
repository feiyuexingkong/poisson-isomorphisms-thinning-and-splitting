module

public import LowBand

@[expose] public section

/-!
# All lower count distributions from a fixed source size
-/
open Real Set Filter MeasureTheory
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Tori.Bands
open Counts TV

variable {a b x v : ℝ}

variable {n : ℕ} {q : Counts.Seq}

def exactCount (n k : ℕ) : ℝ := if k = n then 1 else 0

lemma exact_law (n : ℕ) : Law (exactCount n) := by
  refine ⟨fun k => ?_,hasSum_ite_eq n 1⟩
  unfold exactCount
  split <;> norm_num

lemma exact_before (n j : ℕ) : before (exactCount n) j = if n < j then 1 else 0 := by
  simp [before,exactCount]

lemma fixed_criterion (hn : 0 < n) (hq : Law q) (e : ∀ k, n < k → q k = 0) :
    Criterion (exactCount (n+1)) q 0 := by
  constructor
  · intro j _
    have hi := (exact_law (n+1)).nonneg (j+1)
    have p : excess (exactCount (n+1)) q (j+1) ≤ exactCount (n+1) (j+1) := by
      unfold excess
      split
      · exact le_rfl
      · exact hi
    refine (add_le_add le_rfl p).trans ?_
    rw [← before_succ]
    by_cases h : j < n
    · rw [exact_before,ite_eq_right (by omega : ¬ n+1 < j+1+1)]
      exact before_nonneg hq.nonneg _
    have t : HasSum q (before q (j+1)) := hasSum_sum_of_ne_finset_zero fun k hk =>
      e _ (by have g := mt Finset.mem_range.mpr hk; omega)
    rw [t.unique hq.total]
    exact before_bound (exact_law _).nonneg (exact_law _).total _
  · rw [zero_mul,add_zero]
    simp only [excess,exactCount,ite_eq_right (by omega : (0:ℕ) ≠ n+1),
      ite_eq_right (by omega : (1:ℕ) ≠ n+1),ite_self,add_zero]
    exact hq.nonneg _

def partialDrop (n : ℕ) (x : ℝ) (k : ℕ) :=
  (1-x) * exactCount 0 k + x * exactCount n k

lemma partial_law (h : x ∈ Icc (0:ℝ) 1) (n : ℕ) : Law (partialDrop n x) := by
  refine ⟨fun k => add_nonneg (mul_nonneg (sub_nonneg.mpr h.2) ((exact_law _).nonneg _))
    (mul_nonneg h.1 ((exact_law _).nonneg _)),?_⟩
  have q := ((exact_law 0).total.mul_left (1-x)).add ((exact_law n).total.mul_left x)
  rw [mul_one,mul_one,sub_add_cancel] at q
  exact q

theorem partial_criterion (hn : 0 < n) (h : x ∈ Icc (0:ℝ) 1) :
    Criterion (exactCount (n+1)) (partialDrop n x) 0 := by
  refine fixed_criterion hn (partial_law h n) fun k hk => ?_
  simp [partialDrop,exactCount,hk.ne',(hn.trans hk).ne']

end Tori.Bands
end EquivariantThinning
