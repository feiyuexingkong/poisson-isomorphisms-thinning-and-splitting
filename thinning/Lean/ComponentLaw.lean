module

public import PairAngles

@[expose] public section

/-!
# The exact count criterion within each individual coordinate torus
-/
open MeasureTheory Set Filter
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Tori
namespace Family
open Cube EquivariantThinning.Ordering IIDCloud

variable {I S : Type*} [Fintype I] [MeasurableSpace S]
variable (F : Family I S)

open TV Pair Counts

theorem component_tau (i : I) : tau (F.comp i) F.G = 0 := by
  obtain ⟨a,h,b⟩ := F.all_rates
  have e : 2 * firstMass (F.comp i) (F.winner a) univ = 1 := by
    rw [firstMass,h.rectangle i i MeasurableSet.univ,probReal_univ,mul_one,two_mul]
    exact b i i
  have k := hit_winner (ν := F.comp i) (B := univ) h.admissible
    (show MeasurableSet (single ⁻¹' (univ : Set (Cloud S))) by simp)
  rw [preimage_univ,univ_inter,preimage_univ,e] at k
  exact le_antisymm (by linarith only [covered_bound (F.comp i) h.admissible,k])
    (tau_unit _ _).1

end Family

namespace Coordinates

variable {I D : Type*} [Fintype I] [Fintype D]
variable [MeasurableSpace I] [MeasurableSingletonClass I]
variable (J : I → Finset D) (nonempty : ∀ i, (J i).Nonempty)
variable (w : I → ℝ) (pos : ∀ i, 0 < w i) (total : ∑ i, w i = 1)

include nonempty in
theorem component_statistic (i : I) : PairStatistic (comp J i) (action J) := by
  let r := angle J nonempty
  refine ⟨fun p => min (r p) (r p.swap),
    (angle_meas J nonempty).min ((angle_meas J nonempty).comp measurable_swap),?_,
    fun x y => min_comm _ _,?_⟩
  · filter_upwards [support J i] with x hx
    intro t
    have g : ¬edge J (label J x) i := by
      rw [hx,edge,Finset.inter_self]
      exact not_not.mpr (nonempty i)
    filter_upwards [diffuse J nonempty x i g t,
      diffuse J nonempty x i g (turn (-(t : UnitAddCircle))),support J i] with y m n hy
    change min (angle J nonempty (x,y)) (angle J nonempty (y,x)) ≠ t
    rcases min_choice (angle J nonempty (x,y)) (angle J nonempty (y,x)) with e|e
    · exact e.symm ▸ m
    · intro p
      rw [e] at p
      apply n
      rw [← p]
      exact reverse_angle J nonempty x y (by rwa [hy])
  · rintro _ ⟨z,rfl⟩ x y
    exact congrArg₂ min (angle_invariant J nonempty z x y) (angle_invariant J nonempty z y x)

theorem component_criterion (i : I) {p q : Counts.Seq} (hp : Counts.Law p) (hq : Counts.Law q) :
    let F := family J nonempty w pos total
    Feasible (F.comp i) F.G p q ↔ Counts.Criterion p q 0 := by
  intro F
  rw [Feasible,thinning_iff (fun g h => F.preserves g h i) (component_statistic J nonempty i)
    hp hq,F.component_tau]

end Coordinates
end Tori
end EquivariantThinning
