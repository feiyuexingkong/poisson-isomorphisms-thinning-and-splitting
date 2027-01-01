module

public import ThreeMoves

@[expose] public section

/-!
# Financing the low-count changes at large scale

The low charges have degree at most m in the common scale. The finitely
many debited edge cells have degree at least m+1, and none pays for an
axis move. The argument imposes no ordering of the three rates.
-/

open Real Set Function Filter FinitePoissonSplitting
noncomputable section
namespace PoissonGroups
namespace Three

variable {m : ℕ} {x p : Cell} {a b c t : ℝ}

lemma high_nonneg (low : total p ≤ m) (safe : ¬(Edge m x ∧ total x ≤ 2*m+1)) :
    0 ≤ high m p x := by
  have h₁ : 0 ≤ atom (gain₁ m p) x - atom (pay₁ m p) x := by
    by_cases e : x = pay₁ m p
    · subst x
      simp [Edge,pay₁,total] at safe
      unfold total at low
      have z : p.2.2 = 0 := by omega
      simp [pay₁,gain₁,z]
    simp only [atom,ite_eq_right e,sub_zero]
    split <;> norm_num
  have h₂ : 0 ≤ atom (gain₂ m p) x - atom (pay₂ m p) x := by
    by_cases e : x = pay₂ m p
    · subst x
      simp [Edge,pay₂,total] at safe
      unfold total at low
      have z : p.2.1 = 0 := by omega
      simp [pay₂,gain₂,total,z]
    simp only [atom,ite_eq_right e,sub_zero]
    split <;> norm_num
  exact add_nonneg h₁ h₂

lemma high_improper (bad : ¬ Proper x) (p : Cell) (m : ℕ) : high m p x = 0 := by
  have h₁ : x = gain₁ m p ↔ x = pay₁ m p := by
    constructor <;> rintro rfl <;>
      simp [Proper,first,second,third,total,gain₁,pay₁,Prod.mk.injEq] at * <;> omega
  have h₂ : x = gain₂ m p ↔ x = pay₂ m p := by
    constructor <;> rintro rfl <;>
      simp [Proper,first,second,third,total,gain₂,pay₂,Prod.mk.injEq] at * <;> omega
  simp only [high,atom,h₁,h₂,sub_self,add_zero]

def Pot (m : ℕ) (W : Weight) := 2 * ∑ p ∈ small m, W p

structure Funds (a b c : ℝ) (m : ℕ) : Prop extends Size a b c m where
  enough : ∀ x, Edge m x → total x ≤ 2*m+1 → Pot m (base a b c) ≤ base a b c x

lemma change_cost {W : Weight} (hw : ∀ x, 0 ≤ W x) (hi : m < total x) :
    -Pot m W ≤ change m W x := by
  rw [change_high _ hi,Pot,Finset.mul_sum,← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum ?_
  intro p _
  exact le_trans (by linarith : -(2 * W p) ≤ W p * -2)
    (mul_le_mul_of_nonneg_left (high_bound m p x) (hw p))

lemma pot_bound (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (ht : 1 ≤ t) (m : ℕ) :
    Pot m (base (t*a) (t*b) (t*c)) ≤ t^m * Pot m (base a b c) := by
  unfold Pot
  rw [mul_left_comm (t^m),Finset.mul_sum _ _ (t^m)]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) (by norm_num)
  intro p hp
  rw [base_scale]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht (mem_small.mp hp))
    (base_pos ha hb hc p).le

lemma enough_eventually (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (m : ℕ) :
    ∀ᶠ t : ℝ in atTop, ∀ x ∈ small (2*m+1), Edge m x →
      Pot m (base (t*a) (t*b) (t*c)) ≤ base (t*a) (t*b) (t*c) x := by
  apply (eventually_all_finset _).mpr
  intro x _
  filter_upwards [eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (Pot m (base a b c) / base a b c x)] with t ht hq
  intro hx
  have pos := base_pos ha hb hc x
  have n : m+1 ≤ total x := by unfold Edge at hx; unfold total; omega
  have h := (div_le_iff₀ pos).mp hq
  refine (pot_bound ha hb hc ht m).trans ?_
  rw [base_scale]
  refine (mul_le_mul_of_nonneg_left h (pow_nonneg (zero_le_one.trans ht) m)).trans ?_
  rw [← mul_assoc,← pow_succ]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht n) pos.le

lemma capacity_eventually (a : ℝ) (hb : 0 < b) (hc : 0 < c) (m : ℕ) :
    ∀ᶠ t : ℝ in atTop, t*a ≤ ((m:ℝ)+1) * (t*b * (t*c)) := by
  filter_upwards [eventually_ge_atTop (0:ℝ),
    eventually_ge_atTop (a / (b*c))] with t ht h
  have e := (div_le_iff₀ (mul_pos hb hc)).mp h
  calc
    t*a ≤ t*(t*(b*c)) := mul_le_mul_of_nonneg_left e ht
    _ = t*b * (t*c) := by ring
    _ ≤ _ := le_mul_of_one_le_left (by positivity) (by simp)

theorem funds_eventually (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hm : 2 ≤ m) :
    ∀ᶠ t : ℝ in atTop, Funds (t*a) (t*b) (t*c) m := by
  filter_upwards [eventually_gt_atTop (0:ℝ),capacity_eventually a hb hc m,
    capacity_eventually b hc ha m,capacity_eventually c ha hb m,
    enough_eventually ha hb hc m] with t ht ca cb cc funds
  exact ⟨⟨hm,mul_pos ht ha,mul_pos ht hb,mul_pos ht hc,ca,cb,cc⟩,
    fun x hx l => funds _ (mem_small.mpr l) hx⟩

end Three
end PoissonGroups
