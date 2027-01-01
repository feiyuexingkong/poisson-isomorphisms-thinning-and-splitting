module

public import ProductRadii

@[expose] public section

/-!
# Homogeneous Poisson product isomorphisms with coding volume tails
-/

open MeasureTheory MeasurableSpace Set Filter Function TopologicalSpace Metric Bornology
open UniversalPoisson UniversalPoisson.Config FinitePoissonSplitting
open scoped ENNReal NNReal

noncomputable section
namespace Homogeneous
open IIDCloud
variable {E : Type*} [MetricSpace E] [MeasurableSpace E] {η : Measure E}

variable {S : Scene η} {F : FrameFamily S} {r : ℝ}
  {μ ν : Measure (Config E)} {a b : ℝ≥0}

structure ProductIso (S : Scene η) (b : ℝ≥0) (f : InjectExtra E) (g : PackExtra E) : Prop where
  forward : ∀ u ∈ S.moves, ∀ X, f (carry u X) = Prod.map (carry u) (carry u) (f X)
  backward : ∀ u ∈ S.moves, ∀ X Y, g (carry u X, carry u Y) = carry u (g (X,Y))
  laws : ∀ {a : ℝ≥0}, 0 < a → ∀ {μ ν : Measure (Config E)},
    Poisson η a μ → Poisson η b ν →
      TwoWay μ (μ.prod ν) f g ∧ (Geodesic E →
        Certified S μ (readsSplit S.o f) ∧ Certified S (μ.prod ν) (readsPack S.o g))

structure IntensityIso (S : Scene η) (a b : ℝ≥0) (f g : Config E → Config E) : Prop where
  forward : ∀ u ∈ S.moves, ∀ X, f (carry u X) = carry u (f X)
  backward : ∀ u ∈ S.moves, ∀ X, g (carry u X) = carry u (g X)
  laws : ∀ {μ ν : Measure (Config E)}, Poisson η a μ → Poisson η b ν →
    TwoWay μ ν f g ∧ (Geodesic E →
      Certified S μ (reads S.o f) ∧ Certified S ν (reads S.o g))

lemma equal_laws (P : Poisson η a μ) (Q : Poisson η a ν) : μ = ν := by
  have := P.prob
  have := Q.prob
  exact law_ext fun _ m d => (P.avoid m d).trans (Q.avoid m d).symm

variable [BorelSpace E] [ProperSpace E] [NoncompactSpace E]
  [η.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts η] [NullSingletonClass η]

namespace Layout
variable (p : Layout F r) (t : Pattern p) [Nonempty E] [IsProbabilityMeasure ν]

include t in
theorem product_system (Q : Poisson η b ν) :
    ProductIso S b (p.split ν) (p.pack ν) := by
  refine ⟨fun _ m => p.split_move m Q,fun _ m => p.pack_move m Q,?_⟩
  intro a ha μ ρ P Q'
  have e := equal_laws Q' Q
  subst ρ
  have h := t.regular P ha alone_meas (p.alone_pos ha)
  exact ⟨p.split_iso ν P Q h,fun geo => p.both_radii t geo P ha ν⟩

variable [IsProbabilityMeasure μ]

omit [NoncompactSpace E] in
lemma converted_move (P : Poisson η a μ) (Q : Poisson η b ν) {u : E ≃ᵢ E}
    (m : u ∈ S.moves) (X : Config E) :
    p.convertRate μ ν (carry u X) = carry u (p.convertRate μ ν X) := by
  rw [convertRate,comp_apply,comp_apply,p.split_move m Q]
  exact p.pack_move m P _ _

include t in
theorem intensity_system (P : Poisson η a μ) (Q : Poisson η b ν)
    (ha : 0 < a) (hb : 0 < b) :
    IntensityIso S a b (p.convertRate μ ν) (p.convertRate ν μ) := by
  refine ⟨fun _ m => p.converted_move P Q m,fun _ m => p.converted_move Q P m,?_⟩
  intro τ ρ P' Q'
  have e := equal_laws P' P
  have d := equal_laws Q' Q
  subst τ ρ
  have f := ((p.product_system t Q).laws ha P Q).1
  have g := ((p.product_system t P).laws hb Q P).1
  exact ⟨(f.then_map (TwoWay.flip μ ν)).then_map g.symm,fun geo =>
    ⟨p.converted_radius t geo P ha Q hb,p.converted_radius t geo Q hb P ha⟩⟩

end Layout

/-- The target intensity determines the product maps. Their laws hold
simultaneously at all positive source intensities, and each fixed pair
of intensities admits a direct two-way isomorphism. -/
theorem iso (F : FrameFamily S) (hb : 0 < b) :
    (∃ f g, ProductIso S b f g) ∧
    ∀ a : ℝ≥0, 0 < a → ∃ f g, IntensityIso S a b f g := by
  have : Nonempty E := ⟨S.o⟩
  obtain ⟨p,⟨t⟩⟩ := layout_exists F zero_lt_one
  obtain ⟨ν,Q⟩ := poisson_exists S.o b (η := η)
  have := Q.prob
  refine ⟨⟨_,_,p.product_system t Q⟩,?_⟩
  intro a ha
  obtain ⟨μ,P⟩ := poisson_exists S.o a (η := η)
  have := P.prob
  exact ⟨_,_,p.intensity_system t P Q ha hb⟩

end Homogeneous
