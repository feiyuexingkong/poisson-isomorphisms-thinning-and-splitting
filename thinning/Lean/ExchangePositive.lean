module

public import ExchangeTable

@[expose] public section

/-!
# The corrected allocation has no negative entries
-/
open Set Function
open scoped Classical
noncomputable section
namespace EquivariantThinning.Tori.Late.Repair

variable {I L : Type*} [Fintype I] [Fintype L] {c : L}

variable {w : L → ℝ} {p : Proper I → ℝ} {D : Plain I c → Proper I}

structure Baseline (w : L → ℝ) (p : Proper I → ℝ) (D : Plain I c → Proper I) : Prop where
  positive : ∀ i, 0 < w i
  total : ∑ i, w i = 1
  nonneg : ∀ r, 0 ≤ p r
  normalized : ∑ r, p r = 1
  enough : ∀ x, (1-w c) / w c ≤ p (D x)

namespace Baseline
variable (h : Baseline w p D)
include h

lemma assigned (y : I → L) (b : Proper I) : 0 ≤ table w p D y b := by
  have m := mass_nonneg (fun i => (h.positive i).le) (I := I)
  by_cases e : ∀ i, y i ≠ c
  · rw [table_pure w D h.normalized ⟨y,e⟩]
    exact mul_nonneg (m _) (by unfold unitAt; split <;> norm_num)
  push Not at e
  obtain ⟨i,t⟩ := e
  rw [table_other w p D t]
  by_cases u : ∃ x, D x = b
  · obtain ⟨z,rfl⟩ := u
    have q := (cost_bound (fun j => (h.positive j).le) h.total (h.positive c) t).trans
      (mul_le_mul_of_nonneg_left (h.enough z) (m y))
    suffices a : -(mass w y * p (D z)) ≤
        ∑ x ∈ parents c y, mass w x.val * ∑ r, p r * exchange x (D x) r y (D z) by
      linarith only [a]
    refine le_trans (neg_le_neg q) ?_
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro x _
    rw [← mul_neg_one]
    apply mul_le_mul_of_nonneg_left _ (m _)
    calc
      (-1:ℝ) = ∑ r, p r * -1 := by rw [← Finset.sum_mul,h.normalized,one_mul]
      _ ≤ _ := Finset.sum_le_sum fun r _ =>
        mul_le_mul_of_nonneg_left (le_trans (neg_le_neg (show unitAt (D x) (D z) ≤ 1 by
          unfold unitAt; split <;> norm_num)) (exchange_bound x (D x) r y (D z))) (h.nonneg _)
  refine add_nonneg (mul_nonneg (m _) (h.nonneg _)) (Finset.sum_nonneg fun x _ =>
    mul_nonneg (m _) (Finset.sum_nonneg fun r _ => mul_nonneg (h.nonneg _) ?_))
  have q : unitAt (D x) b = 0 := ite_eq_right (fun e => u ⟨x,e.symm⟩)
  exact le_trans (by rw [q,neg_zero]) (exchange_bound x (D x) r y b)

lemma mass_pos (y : I → L) : 0 < mass w y := Finset.prod_pos fun _ _ => h.positive _

end Baseline

end EquivariantThinning.Tori.Late.Repair
