module

public import TowerConstruct

@[expose] public section

/-!
# The marked splitting attaining every translation bound

No auxiliary randomness is used. The count-table threshold is exactly
the one required for the unmarked bounded-window construction.
-/

open MeasureTheory MeasurableSpace Set Filter Function TopologicalSpace IIDCloud
open UniversalPoisson.Codes FinitePoissonSplitting
open scoped ENNReal Pointwise

noncomputable section
namespace PoissonGroups

open Marked Binary

namespace Tower
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
  [WeaklyLocallyCompactSpace G] (U : Tower G) (η : Measure G) [η.IsHaarMeasure]
  {a b : ℝ}

theorem sharp (hnd : ¬ DiscreteTopology G) (hb : 0 < b) (hle : b ≤ a)
    (hv : 9*a/b^2 ≤ η.real U.base.H)
    (grow : Tendsto (fun k => η.real (U.chain k).H) atTop atTop) :
    ∃ F H A B, U.Sharp η a b F H A B := by
  have := group_standard G
  have := U.base.standard
  have := U.base.countableTopology
  have := U.base.probability η
  have := U.base.diffuse η hnd
  have := U.base.left_invariant η
  have mc (i : U.Site) : Measurable (U.base.place i) := (U.base.embedding _).measurable
  have q := translation_ready (U.base.normalized η) mc U.base.place_injective
  have mp : ∀ g ∈ lefts U.base.H, MeasurePreserving g (U.base.normalized η) (U.base.normalized η) := by
    rintro _ ⟨s,rfl⟩
    exact measurePreserving_mul_left _ s
  have tr (t : G) := translation_preserves mc U.nest (U.translation t).cells
    (g := (U.translation t).coord) (fun i => ⟨(U.translation t).offset i,rfl⟩) t
    (U.translation t).at_point
  obtain ⟨hs,le⟩ := scale_from_volume hb hle hv
  obtain ⟨F,H,A,B,s,_⟩ := U.construct η hnd (hb.trans_le hle) hb grow _ q (Subset.rfl) mp
    (fun _ hn => ⟨groupCode _ hn⟩) (le_refl 2) (translationPlan hs le) tr
  exact ⟨F,H,A,B,s⟩

theorem sharp_remaining [NoncompactSpace G] (hnd : ¬ DiscreteTopology G)
    (nr : Remaining G) (hb : 0 < b) (hle : b ≤ a) (r : ℝ) :
    ∃ U : Tower G, r ≤ η.real U.base.H ∧
      Tendsto (fun k => η.real (U.chain k).H) atTop atTop ∧
      ∃ F H A B, U.Sharp η a b F H A B := by
  obtain ⟨D,mono,cov,h,grow⟩ := remaining_exhaustion η nr (max r (9*a/b^2))
  let W : Tower G := ⟨D,mono,cov⟩
  exact ⟨W,(le_max_left _ _).trans h,grow,
    W.sharp η hnd hb hle ((le_max_right _ _).trans h) grow⟩

end Tower
end PoissonGroups
