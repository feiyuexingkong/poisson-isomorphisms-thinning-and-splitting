module

public import DeliveryMass

@[expose] public section

/-!
# The mass of the one-circle one-torus event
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

open Necessity
variable {a b : ℝ}

lemma measure_center (p : ℕ) [Fact p.Prime] :
    (D.law p).real {x : X p | label x = none} = D.c := (D.model p).fibre_mass none

lemma measure_circle (p : ℕ) [Fact p.Prime] :
    (D.law p).real {x : X p | label x = none}ᶜ = D.a := by
  have h : MeasurableSet {x : X p | label x = none} := (D.model p).fibre none
  rw [measureReal_compl h,probReal_univ,D.measure_center,c,sub_sub_cancel]

lemma mixed_point (p : ℕ) [Fact p.Prime] :
    pointProb (D.law p) 2 (D.fiber doublet) = 2*D.a*D.c := by
  let A := {x : X p | label x = none}
  let B := (A ×ˢ Aᶜ) ∪ (Aᶜ ×ˢ A)
  have m : MeasurableSet A := (D.model p).fibre none
  have d : Disjoint (A ×ˢ Aᶜ) (Aᶜ ×ˢ A) := disjoint_left.mpr fun _ h t => t.1 h.1
  let f := fun x : Fin 2 → X p => (x 0,x 1)
  have e : sample ⁻¹' D.fiber doublet =ᵐ[iid (D.law p) 2] f ⁻¹' B := by
    filter_upwards [ae_injective (D.law p) 2] with x hx
    have q : (D.core (sample x)).card = count A (sample x) := rfl
    rw [mem_preimage,D.fiber_doublet,card_sample hx,q,count_sample A hx,Finset.card_filter,
      Fin.sum_univ_two]
    by_cases i : x 0 ∈ A <;> by_cases j : x 1 ∈ A <;> simp [f,B,i,j]
  have u : MeasurePreserving f (iid (D.law p) 2) ((D.law p).prod (D.law p)) :=
    mp_pair _ (by decide : (0:Fin 2) ≠ 1)
  rw [pointProb,measureReal_congr e,u.measureReal_preimage
    ((m.prod m.compl).union (m.compl.prod m)).nullMeasurableSet,
    measureReal_union d (m.compl.prod m),measureReal_prod_prod,measureReal_prod_prod]
  unfold A
  rw [D.measure_center,D.measure_circle]
  ring

lemma mixed_mass (p : ℕ) [Fact p.Prime] (h : 0 ≤ a) :
    (D.input p a).real (D.fiber doublet) = D.mixed a := by
  rw [input,process_support _ (pois_law h) (D.fiber_meas doublet)
    (n := 2) (fun C t => ((D.fiber_doublet C).mp t).1),D.mixed_point,mixed,mul_comm]

lemma doublet_active {z : Vec p} (h : doublet z) : active z :=
  ⟨h.1.ge,by rw [h.2]; exact Nat.zero_lt_one⟩

lemma doublet_no_high {z : Vec p} (h : doublet z) (a b : ℝ) (η : Bool) :
    D.highRate a b η z = 0 := by
  apply D.quota_one
  have e := length_add (less z)
  rw [show Rounding.duplicate (less z) none = z from plus_less (doublet_active h).2,h.1] at e
  omega

lemma doublet_outside {C : Cloud (X p)} (h : C ∈ D.fiber doublet) :
    (D.outside C).card = 1 ∧ (D.core (D.outside C)).card = 0 := by
  obtain ⟨a,b⟩ := (D.fiber_doublet C).mp h
  refine ⟨by have := D.partition_card C; omega,?_⟩
  change (D.core (D.outside C)).pts.card = 0
  rw [Finset.card_eq_zero]
  exact Finset.eq_empty_iff_forall_notMem.mpr fun x hx => by
    have q := (D.mem_core _ x).mp hx
    exact ((D.mem_outside _ x).mp q.1).2 q.2

end Density
end EquivariantThinning.Tori.Late.Cycle
