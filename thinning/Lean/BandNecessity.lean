module

public import BandPressure

@[expose] public section

/-!
# The low-intensity necessity and the outer bound for all source means up to one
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

variable {F} {a b : ℝ} [StandardBorelSpace S]
local notation "m" => Fintype.card I

theorem IndependentRotations.floor_pressure (t : F.IndependentRotations) (w : F.EqualWeights)
    (hm : 2 ≤ m) (ha : 0 < a) (u : a ≤ 1) (hb : 0 ≤ b) (l : b < a)
    (f : Feasible F.law F.G (pois a) (pois b)) :
    unassigned m a ⌊scale m a b⌋₊ ≤ pois b 0 := by
  obtain ⟨r,h,q,e⟩ := slots ha u hb l f
  exact t.pressure w hm h (fun i => Nat.le_floor (t.slot_lo w hm ha h (q i).1)) e

/-- Lemma 10.3. -/
theorem IndependentRotations.outer (t : F.IndependentRotations) (w : F.EqualWeights)
    (hm : 2 ≤ m) (ha : 0 < a) (u : a ≤ 1) (hb : 0 ≤ b) (l : b < a)
    (f : Feasible F.law F.G (pois a) (pois b)) :
    Int.fract (scale m a b) ≤ 1/2 + tail (pois a) 3 / (m * Bands.orbit m a 2) := by
  have p := t.floor_pressure w hm ha u hb l f
  rw [unassigned,pairs hm] at p
  have z := tail_nonneg (pois_law hb) 2
  simp only [tail,before_succ,before_zero,zero_add] at z
  have h := scale_nonneg hm ha hb
  rw [Int.fract,← natCast_floor_eq_intCast_floor h]
  generalize t' : ⌊scale m a b⌋₊ = k at p ⊢
  have t0 := mul_pos (card_pos hm) (orbit_pos hm ha 2)
  simp only [scale,tail,before_succ,before_zero,zero_add]
  rw [sub_le_iff_le_add,add_comm (1/2:ℝ),add_assoc,div_le_iff₀ t0]
  rw [add_mul,div_mul_cancel₀ _ t0.ne']
  linarith only [z,p,pair_scaled hm a]

/-- Necessity of the inequalities in Theorem 9.2. -/
theorem IndependentRotations.necessary (t : F.IndependentRotations) (w : F.EqualWeights)
    (hm : 2 ≤ m) (ha : 0 < a) (u : a ≤ 1 / m) (hb : 0 ≤ b) (l : b < a)
    (f : Feasible F.law F.G (pois a) (pois b)) :
    test m a b := by
  have g : a ≤ 1 := by linarith only [Bands.small hm u]
  obtain ⟨r,h,q,e⟩ := slots ha g hb l f
  have z := scale_nonneg hm ha hb
  have d (i) : degree r i = ⌊scale m a b⌋₊ := by
    exact ((Nat.floor_eq_iff z).mpr
      ⟨t.slot_lo w hm ha h (q i).1,t.slot_hi w hm ha u h (q i).2⟩).symm
  exact ⟨_,uniform_bound hm d (t.total_degree h),(scale_iff hm ha).mp (Nat.floor_le z),
    t.pressure w hm h (fun i => (d i).le) e⟩

end Family
end Tori
end EquivariantThinning
