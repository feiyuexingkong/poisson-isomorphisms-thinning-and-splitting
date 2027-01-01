module

public import SphereAction
public import PoissonUniversal

@[expose] public section

/-!
# Circle and sphere criteria

The input probability is normalized surface measure. The full isometry
group is specified by the metric on the sphere and rotations are exactly
the restrictions of ambient linear isometries of determinant one.
-/
open MeasureTheory Set Filter Metric Module IIDCloud
open scoped RealInnerProductSpace
noncomputable section
namespace EquivariantThinning
namespace Sphere
open Counts

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {G : Set (Unit E ≃ᵐ Unit E)}

lemma statistic (hd : 2 ≤ finrank ℝ E) (sub : G ⊆ isometries E) :
    PairStatistic (surface E) G := by
  let r := fun p : Unit E × Unit E => ⟪(p.1:E),(p.2:E)⟫
  have c : Continuous r := (continuous_subtypeVal.comp continuous_fst).inner
    (continuous_subtypeVal.comp continuous_snd)
  refine ⟨r,c.measurable,?_,fun _ _ => real_inner_comm _ _,fun g hg => inner_iso (sub hg)⟩
  filter_upwards with x
  intro t
  simpa only [r,ae_iff,not_not] using level_null hd x t

lemma all_preserving (sub : G ⊆ isometries E) :
    ∀ g ∈ G, MeasurePreserving g (surface E) (surface E) :=
  fun g hg => surface_preserving g (sub hg)

lemma swap_criterion (hd : 2 ≤ finrank ℝ E) (sub : G ⊆ isometries E)
    (swap : ∀ x y : Unit E, x ≠ y → ∃ g ∈ G, g x = y ∧ g y = x)
    {p q : Counts.Seq} (hp : Law p) (hq : Law q) :
    Feasible (surface E) G p q ↔ Criterion p q 1 := by
  have ne : Nontrivial E := finrank_pos_iff.mp (by omega : 0 < finrank ℝ E)
  have ns := surface_diffuse hd
  have sb : StandardBorelSpace (Unit E) := by infer_instance
  rw [Feasible,thinning_iff (all_preserving sub) (statistic hd sub) hp hq,tau_of_swap _ swap]

theorem isometry_criterion (hd : 2 ≤ finrank ℝ E)
    {p q : Counts.Seq} (hp : Law p) (hq : Law q) :
    Feasible (surface E) (isometries E) p q ↔ Criterion p q 1 :=
  swap_criterion hd (Set.Subset.refl _) isometries_swap hp hq

theorem rotation_criterion (hd : 3 ≤ finrank ℝ E)
    {p q : Counts.Seq} (hp : Law p) (hq : Law q) :
    Feasible (surface E) (rotations E) p q ↔ Criterion p q 1 :=
  swap_criterion (by omega : 2 ≤ finrank ℝ E) rotations_sub (rotations_swap hd) hp hq

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- All isometries of the circle, in its Euclidean unit-circle realization. -/
theorem circle_isometries {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Feasible (surface (Space 2)) (isometries (Space 2)) (pois a) (pois b) ↔
      Criterion (pois a) (pois b) 1 :=
  isometry_criterion (by simp [Space]) (pois_law ha) (pois_law hb)

/-- Rotations of the two-sphere, as well as every higher dimensional sphere. -/
theorem sphere_rotations {d : ℕ} (hd : 3 ≤ d) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Feasible (surface (Space d)) (rotations (Space d)) (pois a) (pois b) ↔
      Criterion (pois a) (pois b) 1 :=
  rotation_criterion (by simpa [Space] using hd) (pois_law ha) (pois_law hb)

/-- The full isometry group in every ambient dimension at least two. -/
theorem sphere_isometries {d : ℕ} (hd : 2 ≤ d) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Feasible (surface (Space d)) (isometries (Space d)) (pois a) (pois b) ↔
      Criterion (pois a) (pois b) 1 :=
  isometry_criterion (by simpa [Space] using hd) (pois_law ha) (pois_law hb)

end Sphere
end EquivariantThinning
