module

public import SitesTail
public import SelectedField
public import AnchorMotion

@[expose] public section

/-!
# Equivariant random balls in a homogeneous space
-/

open MeasureTheory MeasurableSpace Set Filter Function TopologicalSpace Metric Bornology
open UniversalPoisson UniversalPoisson.Config FinitePoissonSplitting
open scoped ENNReal NNReal

noncomputable section
namespace Homogeneous
open IIDCloud
variable {E : Type*} [MetricSpace E] [MeasurableSpace E] {η : Measure E}
variable {S : Scene η} {F : FrameFamily S} {r : ℝ}

namespace Layout
variable (p : Layout F r) {X Y : Config E} {q y : E}

variable [BorelSpace E] [ProperSpace E]

lemma stationary : StationarySites S p.sites p.span where
  hr := p.span_pos
  meas := p.sites_meas
  move := fun _ hg => p.sites_move hg
  local_test := by
    intro X Y q e
    rw [is_site,is_site,p.selected_agree e]

omit [BorelSpace E] [ProperSpace E] in
lemma outside_site (h : p.selected X q) : q ∈ (p.exterior X).pts := by
  exact p.point ((p.selected_stable (p.edits_exterior X)).mp h)

omit [BorelSpace E] [ProperSpace E] in
lemma outside_frame (h : p.selected X q) :
    near (F := F) X q = near (F := F) (p.exterior X) q :=
  p.near_agree (p.unchanged (p.edits_exterior X) (Or.inl h.1.1))

lemma outside_extra (h : p.selected X q) : p.extra X q ∈ (p.exterior X).pts := by
  have e := p.edits_exterior X
  rw [p.extra_agree h.1.1 (p.unchanged e (Or.inl h.1.1))]
  exact (p.extra_spec ((p.selected_stable e).mp h).1.1).1.1

omit [BorelSpace E] [ProperSpace E] in
lemma disjoint_balls (X : Config E) :
    (p.sites X).pts.PairwiseDisjoint (p.hole X) := by
  intro q hq y hy ne
  exact (p.guards_disjoint ((p.is_site X q).mp hq).1
    ((p.is_site X y).mp hy).1 ne.symm).mono (p.hole_sub _ _) (p.hole_sub _ _)

end Layout

variable [BorelSpace E] [ProperSpace E] [NoncompactSpace E]
    [η.IsOpenPosMeasure] [NullSingletonClass η] {a : ℝ≥0} {μ : Measure (Config E)}

namespace Pattern
variable {p : Layout F r} (t : Pattern p)
include t

theorem plentiful (P : Poisson η a μ) (ha : 0 < a) : ∀ᵐ X ∂μ, X ∈ p.plentiful :=
  p.stationary.plentiful P t.hd (t.occurrence P ha)

theorem independent (P : Poisson η a μ) (ha : 0 < a) :
    MeasurePreserving (fun X => (p.exterior X,p.observations X)) μ
      ((μ.map p.exterior).prod (Measure.infinitePi (fun _ : ℕ =>
        process (onSet η (closedBall p.w r)) (a * η.real (closedBall p.w r))))) :=
  p.observation_law P (t.plentiful P ha)

end Pattern

/-- The frame, anchor and exterior of each ball are recovered from
the exterior alone by the same finite-range tests. Only the product
law uses the auxiliary enumeration. -/
theorem reservoir (F : FrameFamily S) (hr : 0 < r) :
    ∃ p : Layout F r, StationarySites S p.sites p.span ∧
      (∀ X, (p.sites X).pts.PairwiseDisjoint (p.hole X)) ∧
      (∀ X, p.sites (p.exterior X) = p.sites X) ∧
      (∀ X q, p.selected X q → Layout.near (F := F) X q =
        Layout.near (F := F) (p.exterior X) q) ∧
      ∀ {a : ℝ≥0} {μ : Measure (Config E)}, Poisson η a μ → 0 < a →
        (∀ᵐ X ∂μ, X ∈ p.plentiful) ∧
        MeasurePreserving (fun X => (p.exterior X,p.observations X)) μ
          ((μ.map p.exterior).prod (Measure.infinitePi (fun _ : ℕ =>
            process (onSet η (closedBall p.w r)) (a * η.real (closedBall p.w r))))) := by
  obtain ⟨p,⟨t⟩⟩ := layout_exists F hr
  exact ⟨p,p.stationary,p.disjoint_balls,fun X => p.sites_stable (p.edits_exterior X),
    fun _ _ => p.outside_frame,fun P ha => ⟨t.plentiful P ha,t.independent P ha⟩⟩

end Homogeneous
