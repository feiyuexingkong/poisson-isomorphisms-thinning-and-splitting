module

public import Correction

@[expose] public section

/-! # Positive margins for the provisional crossing rate -/
open MeasureTheory Set Filter Function Real PoissonGroups
open scoped Topology
noncomputable section
namespace FinitePoissonSplitting
namespace Closing


variable {a b e : ℝ} {K R M i : ℕ}

namespace Band
variable (h : Band a b K)
include h

lemma t_le (hi : i ≤ K+2) : (i:ℝ)/a ≤ 10001/10000 := by
  have t : (i:ℝ) ≤ K+2 := by exact_mod_cast hi
  rw [div_le_iff₀ h.pa]
  linarith [h.large,h.key.2,h.high]

lemma t_ge (hi : K ≤ i+10) : 9999/10000 ≤ (i:ℝ)/a := by
  have t : (K:ℝ) ≤ i+10 := by exact_mod_cast hi
  rw [le_div_iff₀ h.pa]
  linarith [h.large,h.key.1]

end Band

namespace Ready
variable (h : Ready a b K R M)
include h

lemma slope_range (hi : i ≤ K+2) :
    72/100 ≤ slope a b K R M i ∧ slope a b K R M i ≤ 73/100+9/10*((i:ℝ)/a) := by
  rw [slope]
  obtain ⟨l,r⟩ := h.gain_box hi
  refine ⟨?_,by linarith [h.across_ge i]⟩
  rcases le_total (i:ℝ) (997/1000*a) with e|e
  · linarith [h.across_small e]
  linarith [h.gain_central e,h.across_bound i]

lemma provisional_box (hi : i ≤ K+2) :
    259/1000 ≤ provisional a b K R M i ∧ provisional a b K R M i ≤ 716/1000 := by
  have r : 0 < 1+(i:ℝ)/a := add_pos_of_pos_of_nonneg one_pos
    (div_nonneg (Nat.cast_nonneg _) h.pa.le)
  rw [provisional,le_div_iff₀ r,div_le_iff₀ r]
  obtain ⟨l,u⟩ := h.slope_range hi
  constructor <;> linarith [h.t_le hi]

lemma provisional_eq (i : ℕ) :
    provisional a b K R M i * (1+(i:ℝ)/a) = slope a b K R M i - 1/5 :=
  div_mul_cancel₀ _ (add_pos_of_pos_of_nonneg one_pos
    (div_nonneg (Nat.cast_nonneg _) h.pa.le)).ne'

lemma slope_step (hi : i ≤ K+2) :
    |slope a b K R M (i+1) - slope a b K R M i| ≤ 6/10000 := by
  have e : (9:ℝ)/10/a ≤ 1/10000 := (div_le_iff₀ h.pa).mpr (by linarith [h.large])
  have q := abs_le.mp (h.across_step i)
  obtain ⟨l,u⟩ := h.gain_step hi
  rw [slope,slope,abs_le]
  constructor <;> linarith [q.1,q.2]

lemma provisional_step (hi : i ≤ K+2) :
    |provisional a b K R M (i+1) - provisional a b K R M i| ≤ 1/1000 := by
  have q := abs_le.mp (h.slope_step hi)
  have t := h.provisional_eq (i+1)
  rw [Nat.cast_add_one,add_div] at t
  obtain ⟨l,u⟩ := h.provisional_box hi
  have s : 0 < 1+((i+1:ℕ):ℝ)/a := add_pos_of_pos_of_nonneg one_pos
    (div_nonneg (Nat.cast_nonneg _) h.pa.le)
  have c : 0 ≤ (i:ℝ)/a := div_nonneg (Nat.cast_nonneg _) h.pa.le
  have z : 1/a ≤ 1/10000 := (div_le_iff₀ h.pa).mpr (by linarith [h.large])
  have v : 0 ≤ 1/a := div_nonneg zero_le_one h.pa.le
  rw [abs_le]
  constructor
  · apply (mul_le_mul_iff_left₀ s).mp
    rw [Nat.cast_add_one,add_div]
    linarith [h.provisional_eq i,mul_le_mul_of_nonneg_right u v,q.1]
  · apply (mul_le_mul_iff_left₀ s).mp
    rw [Nat.cast_add_one,add_div]
    linarith [h.provisional_eq i,mul_le_mul_of_nonneg_right l v,q.2]

lemma last_provisional (hl : K ≤ i+5) (hu : i ≤ K) :
    543/1000 ≤ provisional a b K R M i ∧ provisional a b K R M i ≤ 546/1000 := by
  have r : 0 < 1+(i:ℝ)/a := add_pos_of_pos_of_nonneg one_pos
    (div_nonneg (Nat.cast_nonneg _) h.pa.le)
  have v : i ≤ K+2 := by omega
  have z : K ≤ i+10 := by omega
  rw [provisional,slope,h.across_off hl,sub_zero,le_div_iff₀ r,div_le_iff₀ r]
  constructor <;> linarith [h.gain_last z,h.gain_upper v,h.t_ge z,h.t_le v]

end Ready

end Closing
end FinitePoissonSplitting
