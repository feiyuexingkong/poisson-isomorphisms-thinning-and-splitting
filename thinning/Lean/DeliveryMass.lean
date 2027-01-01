module

public import HighDelivery
public import TargetRows

@[expose] public section

/-!
# Exact masses in the central, reserved and rare classes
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

def high (p : ℕ) [Fact p.Prime] := {C : Cloud (X p) | 2 ≤ C.card}

lemma high_meas (p : ℕ) [Fact p.Prime] : MeasurableSet (high p) :=
  measurableSet_le measurable_const measurable_card

lemma high_mass (p : ℕ) [Fact p.Prime] (h : 0 ≤ a) : (D.input p a).real (high p) = many a := by
  have _ := D.prob p h
  have e : high p = (small (X p) 2)ᶜ := by ext; simp [high,small]; omega
  rw [e,measureReal_compl (small_meas _ _),probReal_univ,cdf _ (pois_law h)]
  rfl

lemma fiber_active (C : Cloud (X p)) :
    C ∈ D.fiber active ↔ 2 ≤ C.card ∧ 0 < (D.core C).card := by
  simp only [fiber,mem_ofPred_eq,active,D.length_shape,D.core_shape]

lemma fiber_doublet (C : Cloud (X p)) :
    C ∈ D.fiber doublet ↔ C.card = 2 ∧ (D.core C).card = 1 := by
  simp only [fiber,mem_ofPred_eq,doublet,D.length_shape,D.core_shape]

lemma active_mass (p : ℕ) [Fact p.Prime] (h : 0 ≤ a) :
    (D.input p a).real (D.fiber active) = many a - D.r p * pois a p - D.ordinaryMass p a := by
  have _ := D.prob p h
  have e : D.fiber active = high p \ D.pure p := by
    ext
    rw [D.fiber_active]
    simp only [Set.mem_sdiff,high,pure,mem_ofPred_eq]
    omega
  have u : D.pure p ⊆ high p := fun _ h => h.1
  rw [e,measureReal_sdiff u (D.pure_meas _),D.high_mass _ h,ordinaryMass,ordinary,
    measureReal_sdiff D.E_pure (D.E_meas _),← D.E_prob p h]
  unfold input
  ring

lemma wanted_eq (η : Bool) (p : ℕ) [Fact p.Prime] :
    D.fiber (wanted η (p := p)) = high p \ (if η then D.E p else ∅) := by
  have e (C : Cloud (X p)) : C ∈ D.E p ↔ D.shape C = once := Iff.rfl
  ext C
  cases η <;> simp [fiber,wanted,D.length_shape,high,e]

lemma high_set_mass (p : ℕ) [Fact p.Prime] (d : D.a ≤ 1/4) (w : Window a b) (η : Bool) :
    (D.input p a).real (D.highSet p a b η) = D.reserveMass p b η := by
  have _ := D.prob p w.lo
  have t := D.high_delivery (p := p) d w η MeasurableSet.univ
  rw [preimage_univ,inter_univ,inter_univ,D.wanted_eq] at t
  rw [t,reserveMass]
  cases η with
  | false => simp [D.high_mass p w.lo]
  | true =>
    have u : D.E p ⊆ high p := fun _ h => (D.E_pure h).1
    rw [ite_eq_left rfl,ite_eq_left rfl,measureReal_sdiff u (D.E_meas _),D.high_mass _ w.lo,D.E_prob _ w.lo]

end Density
end EquivariantThinning.Tori.Late.Cycle
