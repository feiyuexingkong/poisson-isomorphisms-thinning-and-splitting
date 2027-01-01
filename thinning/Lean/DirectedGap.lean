module

public import LateAllocation

@[expose] public section

/-!
# Directed gaps on a common circle distinguish all ordered pairs almost surely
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

lemma gap_same {x y : X p} {i : ZMod p} (h : label x = some i) (k : label y = some i) :
    (D.model p).angle (x,y) = turn (value y i - value x i) := by
  have r : ¬Coordinates.edge J (label x) (label y) := by
    rw [Coordinates.edge_iff_disjoint,h,k,J]
    simp
  have s := (Coordinates.common_mem J J_nonempty r).1
  rw [h,J,Finset.mem_singleton] at s
  change Coordinates.angle J J_nonempty (x,y) = _
  rw [Coordinates.angle,ite_eq_right r]
  change turn (Coordinates.direction J x y (Coordinates.common J J_nonempty (label x) (label y))) = _
  rw [h,s]
  rfl

lemma gap_same_inv {x y : X p} {i : ZMod p} (h : label x = some i) (k : label y = some i)
    {g : X p ≃ᵐ X p} (t : g ∈ D.group p) :
    (D.model p).angle (g x,g y) = (D.model p).angle (x,y) := by
  obtain ⟨a,_,⟨z,rfl⟩,rfl⟩ := t
  have v {x : X p} (e : label x = some i) : label (rot a (translate z x)) = some (a+i) := by
    rw [show label (rot a (translate z x)) = shift a (label x) from rfl,e,shift_some]
  change (D.model p).angle (rot a (translate z x),rot a (translate z y)) = _
  rw [D.gap_same (v h) (v k),← (D.model p).invariant (translate z) ⟨z,rfl⟩ x y,
    D.gap_same (show label (translate z x) = some i from h) (show label (translate z y) = some i from k)]
  change turn (value (translate z y) (-a+(a+i)) - value (translate z x) (-a+(a+i))) = _
  rw [neg_add_cancel_left]

lemma gap_ne {i j k l : Fin n} (t : i ≠ j) (s : k ≠ l) (d : (i,j) ≠ (k,l)) :
    ∀ᵐ x ∂iid (D.law p) n, label (x i) = label (x j) →
      (D.model p).angle (x i,x j) ≠ (D.model p).angle (x k,x l) := by
  let F := D.model p
  have m : Measurable (fun x : Fin n → X p => F.angle (x k,x l)) :=
    F.measurable.comp ((measurable_pi_apply _).prodMk (measurable_pi_apply _))
  by_cases e : j ≠ k ∧ j ≠ l
  · exact F.angle_ae t m (fun _ _ a => congrArg F.angle
      (Prod.ext (a _ (Ne.symm e.1)) (a _ (Ne.symm e.2))))
  by_cases b : i ≠ k ∧ i ≠ l
  · let f (x : Fin n → X p) := turn (-(F.angle (x k,x l) : UnitAddCircle))
    have u : Measurable f := turn_measurable.comp
      (((AddCircle.continuous_mk' 1).measurable.comp m).neg)
    have o : Omits i f := by
      intro x y a
      unfold f
      rw [a _ (Ne.symm b.1),a _ (Ne.symm b.2)]
    filter_upwards [F.angle_ae (Ne.symm t) u o] with x hx
    intro h r
    apply hx (Eq.symm h)
    unfold f
    rw [← r]
    exact Coordinates.reverse_angle J J_nonempty _ _ (by
      change ¬Coordinates.edge J (label (x j)) (label (x i))
      rw [h]
      exact F.irrefl _)
  have z : i = l ∧ j = k := by grind
  obtain ⟨rfl,rfl⟩ := z
  exact (D.arcs p).pair_ne t

end Density
end EquivariantThinning.Tori.Late.Cycle
