module

public import WholeChoices

@[expose] public section

/-!
# The discrepancy fits into the two incident repeated-label rows
-/
open MeasureTheory Set Filter IIDCloud
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Tori
namespace CircleRows
open Rounding Bands TV Counts

variable {I : Type*} [Fintype I] {a b : ℝ}
local notation "m" => Fintype.card I

lemma Low.triple (h : Low m a b) : 3 * orbit m b 2 < orbit m a 3 := by
  have t := reserve h.pos (Bands.small h.card h.small) h.nonneg h.upper h.small 2 le_rfl
    (i := 2) le_rfl
  norm_num [mul_one_div] at t
  rw [orbit,orbit,mul_comm (3:ℝ)]
  exact t

lemma Low.ratio (h : Low m a b) : a / m ≤ 1/4 := by
  rw [div_le_iff₀ (card_pos h.card)]
  have t : (2:ℝ) ≤ m := by exact_mod_cast h.card
  linarith only [t,Bands.small h.card h.small]

lemma Low.geometric (h : Low m a b) (k : ℕ) :
    orbit m a (k+1+3) ≤ orbit m a 3 / 4 := by
  have z := h.ratio
  have p := div_pos h.pos (card_pos h.card)
  have u : (a / m)^(k+1) ≤ 1/4 := by
    rw [pow_succ]
    exact (mul_le_of_le_one_left p.le
      (pow_le_one₀ p.le (by linarith only [z]))).trans z
  rw [show orbit m a (k+1+3) = orbit m a 3 * (a / m)^(k+1) by
    rw [orbit,orbit,pow_add]; ring]
  exact (mul_le_mul_of_nonneg_left u (orbit_pos h.card h.pos 3).le).trans_eq (by ring)

lemma Low.levels (h : Low m a b) :
    (∑ t : Level I, orbit m a (t.val+3)) ≤ m * orbit m a 3 / 3 := by
  have p := orbit_pos h.card h.pos 3
  rw [← Finset.sum_range (fun n => orbit m a (n+3))]
  by_cases h2 : m = 2
  · rw [h2,Nat.sub_self,Finset.range_zero,Finset.sum_empty]
    rw [h2] at p
    positivity
  have hm := h.card
  have e : m - 2 = (m-3)+1 := by omega
  rw [e,Finset.sum_range_succ']
  have c : (∑ x ∈ Finset.range (m-3), orbit m a (x+1+3)) ≤
      (m - 3 : ℝ) * (orbit m a 3 / 4) := by
    have l := Finset.sum_le_sum (s := Finset.range (m-3)) (fun k _ => h.geometric k)
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_sub (by omega :
      3 ≤ m),Nat.cast_ofNat] at l
    exact l
  have l : (3:ℝ) ≤ m := by exact_mod_cast (show 3 ≤ m by omega)
  linarith only [c,mul_le_mul_of_nonneg_right l p.le]

namespace Whole
variable (w : Whole I)

def correction (a : ℝ) (i j : I) :=
  (w.discrepancy a j - w.discrepancy a i) / m

lemma correction_symm (a : ℝ) (i j : I) :
    w.correction a j i = -w.correction a i j := by
  rw [correction,correction,← neg_div,neg_sub]

lemma correction_sum (a : ℝ) (i : I) : ∑ j, w.correction a i j = -w.discrepancy a i := by
  have t : 0 < m := Fintype.card_pos_iff.mpr ⟨i⟩
  simp only [correction,← Finset.sum_div,Finset.sum_sub_distrib,w.discrepancy_sum,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,zero_sub,neg_div,
    mul_div_cancel_left₀ _ (by positivity : (m:ℝ) ≠ 0)]

lemma correction_le (h : Low m a b) (i j : I) :
    w.correction a i j ≤ orbit m a 3 / 3 := by
  rw [correction,div_le_iff₀ (card_pos h.card)]
  exact ((w.gap h.card h.pos j i).trans h.levels).trans_eq (by ring)

end Whole

end CircleRows
end Tori
end EquivariantThinning
