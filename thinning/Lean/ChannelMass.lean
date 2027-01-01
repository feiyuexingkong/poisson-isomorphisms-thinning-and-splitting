module

public import LateChannels

@[expose] public section

/-!
# The three occupied channels have the prescribed aggregate masses
-/
open MeasureTheory Set Filter IIDCloud
open scoped Classical
noncomputable section
namespace EquivariantThinning.Tori.Late.Cycle
open Cube EquivariantThinning.Ordering Repair

variable {p n : ℕ} [Fact p.Prime] {S : Type*} [MeasurableSpace S]
open Family Counts TV CircleRows
namespace Density
variable (D : Density)

variable {a b x y : ℝ}

lemma mid_mass (p : ℕ) [Fact p.Prime] (d : D.a ≤ 1/4) (w : Window a b) (η : Bool)
    (hx : x ∈ Icc (0:ℝ) 1) :
    (D.input p a).real (D.midSet p a b η x) =
      (D.input p a).real (D.highSet p a b η) + x * D.mixed a := by
  rw [← D.mixed_mass p w.pos.le]
  refine (D.sum_rows w.pos.le (D.mid_ok p a b η x).meas).unique
    (((D.sum_rows w.pos.le (D.high_ok p a b η).meas).add
      ((D.sum_rows w.pos.le (D.fiber_meas doublet)).mul_left x)).congr_fun fun z => ?_)
  simp only [midSet,highSet,D.slice_conditional z (D.mid_range d w η hx),
    D.slice_conditional z (f := D.highRate a b η) (fun _ => D.quota_range d w _ _),
    D.fiber_conditional,midRate]
  by_cases e : doublet z
  · rw [ite_eq_left e,ite_eq_left (doublet_active e),ite_eq_left (doublet_active e),ite_eq_left e]
    ring
  simp [e]

lemma mixed_choice_mass (p : ℕ) [Fact p.Prime] (d : D.a ≤ 1/4) (w : Window a b) (η : Bool)
    (hx : x ∈ Icc (0:ℝ) 1) : (D.input p a).real (D.mixedChoice p a b η x) = x * D.mixed a := by
  have _ := D.prob p w.pos.le
  rw [mixedChoice,measureReal_sdiff (D.high_mid hx) (D.high_ok _ _ _ _).meas,
    D.mid_mass _ d w η hx,add_sub_cancel_left]

lemma center_choice_mass (p : ℕ) [Fact p.Prime] (d : D.a ≤ 1/4) (w : Window a b) (η : Bool)
    (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    (D.input p a).real (D.centerChoice p a b η x y) =
      y * (D.leftOver p a b η - D.ordinaryMass p a - x * D.mixed a) := by
  have _ := D.prob p w.pos.le
  have u : (D.input p a).real (D.endSet p a b η x y) =
      (D.input p a).real (D.midSet p a b η x) +
      y * ((D.input p a).real (D.fiber active) - (D.input p a).real (D.midSet p a b η x)) := by
    have k := D.sum_rows w.pos.le (D.mid_ok p a b η x).meas
    refine (D.sum_rows w.pos.le (D.end_ok p a b η x y).meas).unique
      ((k.add (((D.sum_rows w.pos.le (D.active_ok p).meas).sub k).mul_left y)).congr_fun fun z => ?_)
    simp only [midSet,endSet,D.slice_conditional z (D.mid_range d w η hx),
      D.slice_conditional z (D.end_range d w η hx hy),D.fiber_conditional,endRate]
    by_cases h : active z <;> simp only [h,ite_true,ite_false] <;> ring
  rw [centerChoice,measureReal_sdiff (D.mid_end d w hx hy) (D.mid_ok _ _ _ _ _).meas,
    u,add_sub_cancel_left,D.mid_mass _ d w η hx,D.high_set_mass _ d w,D.active_mass _ w.pos.le,leftOver]
  ring

lemma picked_ae (p : ℕ) [Fact p.Prime] {a : ℝ} (h : 0 ≤ a) :
    ∀ᵐ C ∂D.input p a, C ∈ D.fiber active → (D.pickCenter C).card = 1 := by
  let A := D.fiber active ∩ {C : Cloud (X p) | (D.pickCenter C).card ≠ 1}
  have m : MeasurableSet A := (D.active_ok p).meas.inter
    (measurableSet_eq_fun (measurable_card.comp (D.center_ok p).meas) measurable_const).compl
  have e (z : Vec p) : (D.conditionalLaw z).real A = 0 := by
    by_cases q : active z
    · rw [measureReal_eq_zero_iff]
      exact measure_mono_null inter_subset_right (ae_iff.mp (D.pick_valid z q.2))
    rw [contact_mass,ite_eq_right q]
  have t := D.sum_rows h m
  simp only [e,mul_zero] at t
  have _ := D.prob p h
  rw [ae_iff]
  simp only [not_imp]
  exact (measureReal_eq_zero_iff).mp (t.unique hasSum_zero)

end Density
end EquivariantThinning.Tori.Late.Cycle
