module

public import AffinePositive
public import OperatorCompact
public import IsometryObstruction

@[expose] public section

/-!
# The affine-isometry splitting on ultrametric vector spaces

An arbitrary permutation of the balls and an independent affine
isometry on each ball describe the full symmetry group. In contrast,
allowing all metric isometries is impossible at positive rates.
-/

open MeasureTheory Set Function Filter TopologicalSpace Metric Multiplicative
open scoped Pointwise Topology
noncomputable section
namespace PoissonGroups
namespace Affine

variable {F E : Type*} [NontriviallyNormedField F] [NormedAddCommGroup E] [NormedSpace F E]
  [ProperSpace E] {a b : ℝ}

lemma round_stable (F : Type*) [NontriviallyNormedField F] [NormedSpace F E]
    (u : Local.Strong E) {r : ℝ} (hr : 0 < r) :
    StableBlock (isometric F E) (roundBlock u hr) := by
  intro g hg x hx
  change g.val (toAdd x) ∈ closedBall (0:E) r
  change toAdd x ∈ closedBall (0:E) r at hx
  rwa [mem_closedBall,dist_zero_right,hg (toAdd x),← dist_zero_right]

variable [MeasurableSpace E] [BorelSpace E]

def ByBalls (F : Type*) [NontriviallyNormedField F] [NormedSpace F E]
    (η : Measure (V E)) (a b : ℝ) (u : Local.Strong E) :=
  ∃ r : ℝ, ∃ hr : 0 < r, ∃ A C,
    WindowSplit η a b (roundBlock u hr).H A C ∧
    (roundBlock u hr).FullSymmetry η
      (actions (action (round_stable F u hr)).Part (roundBlock u hr).H) (a+b) A C ∧
    ∀ μ : Measure (Config (V E)), Config.Poisson η (a+b) μ →
      ∀ g : Operators F E, Isometry (fun x : E => g.val x) →
        ∀ t : V E, Block.Symmetry (aff g t) A μ ∧ Block.Symmetry (aff g t) C μ

theorem by_balls (F : Type*) [NontriviallyNormedField F] [ProperSpace F]
    [NormedSpace F E] [FiniteDimensional F E] [Nontrivial E]
    (η : Measure (V E)) [η.IsHaarMeasure] (u : Local.Strong E) (ha : 0 < a) (hb : 0 < b) :
    ByBalls F η a b u := by
  have := NormedSpace.noncompactSpace F E
  obtain ⟨r,hr,vol⟩ := large_round η u (threshold (max a b) (min a b) (arity F E))
  have h := round_stable F u hr
  obtain ⟨A,C,s,w⟩ := realize η h isometric_compact ha hb vol
  refine ⟨r,hr,A,C,s,w,?_⟩
  intro μ pm g hg t
  have mg := (isometric_iff g).mpr hg
  obtain ⟨la,lc⟩ := w μ pm (aff g t) (aff_bij _ _).1 (affine_mp η h mg t)
  have yes := wreath_of_member η h mg t
  exact ⟨la.mpr yes,lc.mpr yes⟩

section Coordinates
variable {d : ℕ} [NeZero d]

lemma strong_pi (d : ℕ) (u : Local.Strong F) : Local.Strong (Fin d → F) := by
  intro x y z
  apply (dist_pi_le_iff (le_trans dist_nonneg (le_max_left (dist x y) _))).mpr
  intro i
  exact (u (x i) (y i) (z i)).trans (max_le_max
    (dist_le_pi_dist x y i) (dist_le_pi_dist y z i))

variable [ProperSpace F] [MeasurableSpace F] [BorelSpace F]

theorem padic (η : Measure (V (Fin d → F))) [η.IsHaarMeasure] (u : Local.Strong F)
    (ha : 0 < a) (hb : 0 < b) : ByBalls F η a b (strong_pi d u) :=
  by_balls F η (strong_pi d u) ha hb

theorem padic_obstruction {η : Measure (Fin d → F)} [η.IsAddHaarMeasure]
    (u : Local.Strong F) (ha : 0 < a) (hb : 0 < b)
    {μ : Measure (Config (Fin d → F))} {A C : Config (Fin d → F) → Config (Fin d → F)}
    (s : Config.Split η a b μ A C)
    (all : ∀ f : (Fin d → F) → (Fin d → F), Isometry f → Surjective f → Config.Commutes f A μ) :
    False := by
  have nd : ¬ DiscreteTopology (Fin d → F) := by
    intro hd
    have op := isOpen_discrete ({0} : Set (Fin d → F))
    exact (Module.punctured_nhds_neBot F (Fin d → F) 0).ne
      ((isOpen_singleton_iff_punctured_nhds 0).mp op)
  exact Local.no_full_isometry_split (strong_pi d u) nd ha hb s all

end Coordinates
end Affine
end PoissonGroups
