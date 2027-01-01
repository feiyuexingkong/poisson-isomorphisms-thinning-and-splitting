module

public import RelativeLength

@[expose] public section

/-!
# Uniform error estimate for the normalized number of available triples
-/
open MeasureTheory Set Filter IIDCloud
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Tori.Circles
open Counts TV Bands

variable {m k : ℕ} {a b : ℝ}

open Large

def slotRatio (m : ℕ) (a : ℝ) := (slots m a : ℝ) / (m:ℝ)^2

namespace Regime
variable (r : Regime m a)
include r

lemma triples :
    (m.choose 3 : ℝ) = (m:ℝ)^3/6 - (m:ℝ)^2/2 + (m:ℝ)/3 := by
  have t := Nat.choose_succ_right_eq m 2
  change m.choose 3 * 3 = m.choose 2 * (m-2) at t
  have h : (m.choose 3 : ℝ) * 3 = (m.choose 2 : ℝ) * ((m-2:ℕ):ℝ) := by exact_mod_cast t
  rw [Nat.cast_sub r.card,Nat.cast_ofNat,pairs r.card] at h
  linarith only [h]

lemma slot_bounds :
    slotRatio m a ∈ Icc (1/6 - a - 2*(m:ℝ)⁻¹) (1/6) := by
  let c := m.choose 3 - m.choose 2 * pairBudget m a
  have e : (c:ℝ) = (m.choose 3 : ℝ) - (m.choose 2 : ℝ) * pairBudget m a := by
    rw [show c = _ from rfl,Nat.cast_sub (enough_pairs r.size r.pos r.tiny),Nat.cast_mul]
  have p := card_pos r.card
  have z := r.pos
  have x : (48:ℝ) ≤ m := by exact_mod_cast r.size
  have y : (m:ℝ) ≤ (m:ℝ)^2 := by nlinarith only [x]
  have u : (slots m a : ℝ) * m ≤ c := by
    exact_mod_cast (Nat.div_mul_le_self c m)
  have l : (c:ℝ) < (m:ℝ) * ((slots m a:ℝ) + 1) := by
    exact_mod_cast (Nat.lt_mul_div_succ c (show 0 < m by have := r.card; omega))
  have d : (m.choose 2 : ℝ) * pairBudget m a ≤ (m:ℝ)^2 * (m*a) := by
    refine mul_le_mul ?_ (bound_small m z r.tiny) (by positivity) (by positivity)
    rw [pairs r.card]
    linarith only [y,p]
  have lo : (m:ℝ)^3/6 - (m:ℝ)^3*a - 2*(m:ℝ)^2 ≤ (slots m a:ℝ)*m := by
    linarith only [y,p,e,d,l,r.triples]
  have hi : (slots m a:ℝ)*m ≤ (m:ℝ)^3/6 := by
    have h : (c:ℝ) ≤ (m.choose 3:ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
    linarith only [h,y,p,r.triples,u]
  unfold slotRatio
  constructor
  · rw [le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ p
    refine le_trans (le_of_eq ?_) lo
    field_simp
  · rw [div_le_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ p
    linarith only [hi]

lemma inner_formula : innerWidth m a = 1/2 + m*a*slotRatio m a := by
  have p := card_pos r.card
  rw [innerWidth,slotRatio]
  field_simp

end Regime

end Tori.Circles
end EquivariantThinning
