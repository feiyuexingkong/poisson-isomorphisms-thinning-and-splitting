module

public import OrbitProjection

@[expose] public section

/-!
# The three singleton contributions, on arbitrary tests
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

open Pair
variable {a b x y : ℝ} {η : Bool} {B : Set (Cloud (X p))}

lemma one_witness {C : Cloud (X p)} (h : C.card = 1) :
    ∃ x, C = single x ∧ x ∈ C.pts := by
  obtain ⟨x,e⟩ := Finset.card_eq_one.mp h
  have q : C = single x := Cloud.ext e
  exact ⟨x,q,by simp [q]⟩

lemma ordinary_output (h : 0 ≤ a) (m : MeasurableSet B) :
    (D.input p a).real (D.ordinary p ∩ D.pureChoice p ⁻¹' B) =
      D.mean false B * D.ordinaryMass p a := by
  refine D.singleton_on h (D.ordinary_ok p) (D.pureChoice_ok p) ?_ m
  filter_upwards [D.ordinary_single p a] with C e
  intro c
  obtain ⟨x,r,g⟩ := one_witness (e c)
  exact ⟨x,r,iff_of_false (D.pure_avoid c.1 x ((D.pureChoice_ok p).sub C g)) (by decide)⟩

lemma mixed_output (d : D.a ≤ 1/4) (w : Window a b) (η : Bool)
    (hx : x ∈ Icc (0:ℝ) 1) (m : MeasurableSet B) :
    (D.input p a).real (D.mixedChoice p a b η x ∩ D.outside ⁻¹' B) =
      D.mean false B * (x * D.mixed a) := by
  rw [← D.mixed_choice_mass p d w η hx]
  refine D.singleton_on w.pos.le (D.mixedChoice_ok p a b η x) (D.outside_valid p) ?_ m
  exact Eventually.of_forall fun C c => by
    obtain ⟨z,r,g⟩ := one_witness (D.doublet_outside (D.mixed_subset c)).1
    exact ⟨z,r,iff_of_false ((D.mem_outside C z).mp g).2 (by decide)⟩

lemma center_output (d : D.a ≤ 1/4) (w : Window a b) (η : Bool)
    (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (m : MeasurableSet B) :
    (D.input p a).real (D.centerChoice p a b η x y ∩ D.pickCenter ⁻¹' B) =
      D.mean true B * (y * (D.leftOver p a b η - D.ordinaryMass p a - x * D.mixed a)) := by
  rw [← D.center_choice_mass p d w η hx hy]
  refine D.singleton_on w.pos.le (D.centerChoice_ok p a b η x y) (D.center_ok p) ?_ m
  filter_upwards [D.picked_ae p w.pos.le] with C e
  intro c
  obtain ⟨z,r,g⟩ := one_witness (e c.1.1)
  exact ⟨z,r,iff_of_true ((D.mem_core C z).mp (D.center_only C g)).2 rfl⟩

end Density
end EquivariantThinning.Tori.Late.Cycle
