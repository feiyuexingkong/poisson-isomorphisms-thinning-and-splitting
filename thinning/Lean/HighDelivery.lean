module

public import CyclicEvents

@[expose] public section

/-!
# The exact unconditional distribution of all reserved outputs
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

def highRate (a b : ℝ) (η : Bool) (z : Vec p) := D.quota a b η (less z)

def highSet (p : ℕ) [Fact p.Prime] (a b : ℝ) (η : Bool) := D.sliceCut (D.highRate a b η (p := p))

lemma high_stable (a b : ℝ) (η : Bool) : StableRate (D.highRate a b η (p := p)) :=
  fun h => D.quota_stable a b η (shift_less h)

lemma high_ok (p : ℕ) [Fact p.Prime] (a b : ℝ) (η : Bool) : D.Invariant (D.highSet p a b η) :=
  D.slice_ok (D.high_stable _ _ _)

variable {a b : ℝ} {η : Bool}

lemma high_conditional (d : D.a ≤ 1/4) (w : Window a b) (η : Bool)
    (z : Vec p) {B : Set (Cloud (X p))} (m : MeasurableSet B) :
    (D.conditionalLaw (plus z)).real (D.highSet p a b η ∩ D.remove ⁻¹' B) =
      D.quota a b η z * (D.conditionalLaw z).real B := by
  by_cases h : 1 ≤ CircleRows.length z
  · rw [← D.cut_joint z h _ (D.quota_range d w η z) m]
    apply measureReal_congr
    filter_upwards [D.conditional_shape (plus z)] with C e
    simp only [highSet,sliceCut,fiber,mem_inter_iff,mem_ofPred_eq,e,active_plus,h,true_and,highRate,
      less_plus]
  have q : ¬wanted η z := fun v => h (by have := v.1; omega)
  have e : D.highSet p a b η ∩ D.remove ⁻¹' B =ᵐ[D.conditionalLaw (plus z)] ∅ := by
    filter_upwards [D.conditional_shape (plus z)] with C e
    simp [highSet,sliceCut,fiber,e,active_plus,h]
  rw [measureReal_congr e,measureReal_empty,quota,ite_eq_right q,zero_mul]

lemma contact_mass (z : Vec p) (P : Vec p → Prop) (B : Set (Cloud (X p))) :
    (D.conditionalLaw z).real (D.fiber P ∩ B) =
      if P z then (D.conditionalLaw z).real B else 0 := by
  by_cases t : P z
  · rw [ite_eq_left t]
    apply measureReal_congr
    filter_upwards [D.conditional_shape z] with C e
    simp [fiber,e,t]
  have e : D.fiber P ∩ B =ᵐ[D.conditionalLaw z] ∅ := by
    filter_upwards [D.conditional_shape z] with C e
    simp [fiber,e,t]
  rw [measureReal_congr e,measureReal_empty,ite_eq_right t]

theorem high_delivery (d : D.a ≤ 1/4) (w : Window a b) (η : Bool)
    {B : Set (Cloud (X p))} (m : MeasurableSet B) :
    (D.input p a).real (D.highSet p a b η ∩ D.remove ⁻¹' B) =
      (D.input p b).real (D.fiber (wanted η) ∩ B) := by
  let W := D.highSet p a b η ∩ D.remove ⁻¹' B
  let f (z : Vec p) := (D.model p).rowProb a z * (D.conditionalLaw z).real W
  have q : HasSum f ((D.input p a).real W) :=
    D.sum_rows w.pos.le ((D.high_ok _ _ _ _).meas.inter (m.preimage (D.remove_ok _).meas))
  have h (z : Vec p) (u : z ∉ range plus) : f z = 0 := by
    have n := mt (plus_range _).mpr u
    have e : W =ᵐ[D.conditionalLaw z] ∅ := by
      filter_upwards [D.conditional_shape z] with C e
      simp [W,highSet,sliceCut,fiber,e,active,n]
    unfold f
    rw [measureReal_congr e,measureReal_empty,mul_zero]
  have k := (plus_injective.hasSum_iff h).mpr q
  refine k.unique ((D.sum_rows w.lo ((D.fiber_meas _).inter m)).congr_fun fun z => ?_)
  rw [Function.comp_apply]
  unfold f W
  rw [D.contact_mass,D.high_conditional d w η z m,← mul_assoc,D.quota_mass w.pos]
  split <;> simp

end Density
end EquivariantThinning.Tori.Late.Cycle
