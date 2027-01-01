module

public import MixedDegrees
public import BandNotation

@[expose] public section

/-!
# An empty-output bound in terms of an upper bound for the degrees
-/
open MeasureTheory Set Filter
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Tori
namespace Family
open Flow TV

variable {I S : Type*} [Fintype I] [MeasurableSpace S]
variable (F : Family I S)

open Counts Bands

variable {F} {r : I → I → ℝ} {a b : ℝ} {k : ℕ}
local notation "m" => Fintype.card I

lemma IndependentRotations.slot_lo (t : F.IndependentRotations) (w : F.EqualWeights)
    (hm : 2 ≤ m) (ha : 0 < a) (h : F.Rates r) {i : I}
    (lo : pois a 2 * F.amount r i ≤ pois b 1 * F.w i) :
    (degree r i : ℝ) ≤ scale m a b := by
  rw [t.normalized_amount w h,w i,slot_scale hm ha] at lo
  exact (le_add_of_nonneg_right (h.nonneg i i)).trans
    (le_of_mul_le_mul_left lo (orbit_pos hm ha 2))

lemma IndependentRotations.slot_hi (t : F.IndependentRotations) (w : F.EqualWeights)
    (hm : 2 ≤ m) (ha : 0 < a) (l : a ≤ 1 / m) (h : F.Rates r) {i : I}
    (hi : pois b 1 * F.w i ≤ pois a 2 * F.amount r i + hit a (F.w i)) :
    scale m a b < (degree r i : ℝ) + 1 := by
  rw [t.normalized_amount w h,w i,slot_scale hm ha] at hi
  have y := hit_bound ha (show a < 1 by linarith [Bands.small hm l]) l
  have q : 2 * hit a (1 / m) < Bands.orbit m a 2 := by
    rw [orbit_two]
    linarith only [y]
  have p := orbit_pos hm ha 2
  have o := mul_le_mul_of_nonneg_left (h.bound i i) p.le
  change Bands.orbit m a 2 * _ ≤ Bands.orbit m a 2 * _ + _ at hi
  apply lt_of_mul_lt_mul_left _ p.le
  linarith only [hi,q,o]

lemma IndependentRotations.pressure (t : F.IndependentRotations) (w : F.EqualWeights)
    (hm : 2 ≤ m) (h : F.Rates r) (d : ∀ i, degree r i ≤ k)
    (e : pois a 0 + pois a 1 + pois a 2 * (1 - ∑ i, F.amount r i) ≤ pois b 0) :
    unassigned m a k ≤ pois b 0 := by
  have l (i) : pois a 2 * F.amount r i ≤ Bands.orbit m a 2 * ((k:ℝ)+1/2) := by
    rw [t.normalized_amount w h]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · exact_mod_cast d i
    · linarith only [h.bound i i]
  have q := Finset.sum_le_sum (s := Finset.univ) fun i _ => l i
  rw [← Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at q
  rw [mul_sub,mul_one] at e
  rw [unassigned,pairs hm]
  linarith only [q,e,pair_scaled hm a]

lemma uniform_bound (hm : 2 ≤ m) (p : ∀ i, degree r i = k)
    (h : 2 * ∑ i, (degree r i : ℝ) ≤ (m:ℝ) * (m-1 : ℝ)) :
    2*k < m := by
  simp only [p,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  have t : (2:ℝ) * k < m := by
    apply lt_of_mul_lt_mul_left _ (card_pos hm).le
    linarith only [h,card_pos hm]
  exact_mod_cast t

end Family
end Tori
end EquivariantThinning
