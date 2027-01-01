module

public import ExchangePositive

@[expose] public section

/-!
# The full repair identity for arbitrary tests of unordered retained labels
-/
open Set Function
open scoped Classical
noncomputable section
namespace EquivariantThinning.Tori.Late.Repair

variable {I L : Type*} [Fintype I] [Fintype L] {c : L}

variable {w : L → ℝ} {p : Proper I → ℝ} {D : Plain I c → Proper I} {V : (I → L) → Proper I → ℝ}

def score (V f : (I → L) → Proper I → ℝ) := ∑ y, ∑ b, f y b * V y b

lemma score_add (V f g : (I → L) → Proper I → ℝ) :
    score V (fun y b => f y b + g y b) = score V f + score V g := by
  simp only [score,add_mul,Finset.sum_add_distrib]

lemma score_mul (V f : (I → L) → Proper I → ℝ) (x : ℝ) :
    score V (fun y b => x * f y b) = x * score V f := by
  simp only [score,mul_assoc,Finset.mul_sum]

lemma score_sum {J : Type*} [Fintype J] (V : (I → L) → Proper I → ℝ)
    (f : J → (I → L) → Proper I → ℝ) :
    score V (fun y b => ∑ i, f i y b) = ∑ i, score V (f i) := by
  unfold score
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm (f := fun i y => ∑ b, f i y b * V y b)]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_comm

lemma score_adjust (h : Observes V) (x : Plain I c) (s r : Proper I) :
    score V (adjust x s r) = 0 := by
  simp only [score,adjust,add_mul,Finset.sum_add_distrib,elementary,exchange_restore h]
  ring

theorem table_restore (w : L → ℝ) (p : Proper I → ℝ) (D : Plain I c → Proper I)
    (h : Observes V) :
    score V (table w p D) = score V (fun y r => mass w y * p r) := by
  unfold table
  rw [score_add,add_eq_left,score_sum]
  apply Finset.sum_eq_zero
  intro x _
  rw [score_mul,score_sum,Finset.sum_eq_zero,mul_zero]
  intro r _
  rw [score_mul,score_adjust h,mul_zero]

def repaired (w : L → ℝ) (p : Proper I → ℝ) (D : Plain I c → Proper I) (y : I → L)
    (r : Proper I) := table w p D y r / mass w y

namespace Baseline
variable (h : Baseline w p D)
include h

lemma normalized_row (y : I → L) : ∑ b, repaired w p D y b = 1 := by
  rw [show (∑ b, repaired w p D y b) = (∑ b, table w p D y b) / mass w y from
    (Finset.sum_div _ _ _).symm,table_row _ _ h.normalized,div_self (h.mass_pos _).ne']

lemma nonnegative (y : I → L) (b : Proper I) : 0 ≤ repaired w p D y b :=
  div_nonneg (h.assigned _ _) (h.mass_pos _).le

lemma pure (x : Plain I c) (b : Proper I) :
    repaired w p D x.val b = unitAt (D x) b := by
  rw [repaired,table_pure _ _ h.normalized,mul_div_cancel_left₀ _ (h.mass_pos _).ne']

theorem repair (v : Observes V) :
    (∑ y, mass w y * ∑ r, repaired w p D y r * V y r) =
      ∑ y, mass w y * ∑ r, p r * V y r := by
  have e (y r) : mass w y * repaired w p D y r = table w p D y r :=
    mul_div_cancel₀ _ (h.mass_pos _).ne'
  simp only [Finset.mul_sum,← mul_assoc,e]
  exact table_restore _ _ _ v

end Baseline

end EquivariantThinning.Tori.Late.Repair
