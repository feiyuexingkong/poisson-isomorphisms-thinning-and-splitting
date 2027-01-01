module

public import TorusRigid
public import PairObstruction

@[expose] public section

/-!
# The diffuse symmetric statistic test on coordinate tori
-/
open MeasureTheory Set Filter
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Tori
namespace Coordinates

variable {I D : Type*} [Fintype I] [Fintype D]
variable [MeasurableSpace I] [MeasurableSingletonClass I]
variable (J : I → Finset D) (nonempty : ∀ i, (J i).Nonempty)
variable (w : I → ℝ) (pos : ∀ i, 0 < w i) (total : ∑ i, w i = 1)

omit [Fintype I] [Fintype D] [MeasurableSpace I] [MeasurableSingletonClass I] in
lemma reverse_angle (x y : X J) (h : ¬edge J (label J x) (label J y)) :
    angle J nonempty (x,y) = turn (-(angle J nonempty (y,x) : UnitAddCircle)) := by
  have k : ¬edge J (label J y) (label J x) := mt (edge_symm J) h
  simp only [angle,ite_eq_right h,ite_eq_right k,← common_symm J nonempty h,direction]
  rw [turn_back,neg_sub]

theorem statistic_iff :
    PairStatistic (family J nonempty w pos total).law (action J) ↔ ∀ i j, ¬edge J i j := by
  refine ⟨fun h i j e => (family J nonempty w pos total).no_statistic e h, fun a => ?_⟩
  let r := angle J nonempty
  refine ⟨fun p => min (r p) (r p.swap),
    (angle_meas J nonempty).min ((angle_meas J nonempty).comp measurable_swap),?_,
    fun x y => min_comm _ _,?_⟩
  · refine Eventually.of_forall fun x t => Label.mix_ae (fun j => ?_) w
    filter_upwards [diffuse J nonempty x j (a _ _) t,
      diffuse J nonempty x j (a _ _) (turn (-(t : UnitAddCircle)))] with y m n
    change min (angle J nonempty (x,y)) (angle J nonempty (y,x)) ≠ t
    rcases min_choice (angle J nonempty (x,y)) (angle J nonempty (y,x)) with e|e
    · exact e.symm ▸ m
    · intro p
      rw [e] at p
      apply n
      rw [← p]
      exact reverse_angle J nonempty x y (a _ _)
  · rintro _ ⟨z,rfl⟩ x y
    exact congrArg₂ min (angle_invariant J nonempty z x y) (angle_invariant J nonempty z y x)

end Coordinates
end Tori
end EquivariantThinning
