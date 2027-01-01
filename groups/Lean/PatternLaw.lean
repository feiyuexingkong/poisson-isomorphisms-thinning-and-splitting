module

public import PatternGeometry
public import TrialCloud

@[expose] public section

/-!
# Positive probability of an isolated pattern
-/

open MeasureTheory MeasurableSpace Set Filter Function TopologicalSpace Metric Bornology
open UniversalPoisson UniversalPoisson.Config FinitePoissonSplitting
open scoped ENNReal NNReal

noncomputable section
namespace Homogeneous
open IIDCloud
variable {E : Type*} [MetricSpace E] [MeasurableSpace E] {η : Measure E}
variable {S : Scene η} {F : FrameFamily S} {r : ℝ}
namespace Pattern
variable {p : Layout F r} (t : Pattern p)


variable [BorelSpace E] [ProperSpace E] [η.IsOpenPosMeasure] [NullSingletonClass η]
  {μ : Measure (Config E)} {a : ℝ≥0}

lemma success_positive (P : Poisson η a μ) (ha : 0 < a) :
    μ {X | t.success X} ≠ 0 := by
  let C := cut t.base ⁻¹' F.family
  let D := Config.count t.extra ⁻¹' {1}
  have ma : MeasurableSet t.base := measurableSet_closedBall
  have mb : MeasurableSet t.extra := measurableSet_ball
  have mr : MeasurableSet t.rest := MeasurableSet.inter measurableSet_closedBall (ma.union mb).compl
  have ba : IsBounded t.base := isBounded_closedBall
  have bb : IsBounded t.extra := isBounded_ball
  have br : IsBounded t.rest := isBounded_closedBall.subset sdiff_subset
  have pa : η t.base ≠ 0 := (measure_closedBall_pos η S.o t.hd).ne'
  have pb : η t.extra ≠ 0 := (measure_ball_pos η t.z (by norm_num : (0:ℝ)<1)).ne'
  have mc : MeasurableSet C := F.borel.preimage (measurable_cut ma)
  have md : MeasurableSet D := (P.mcount _ mb bb) (measurableSet_singleton _)
  have hc : μ C ≠ 0 := positive_pattern P ha ma ba pa F.borel t.positive
  have hd : μ D ≠ 0 := by
    unfold D
    rw [P.mass mb bb]
    have := NNReal.coe_pos.mpr ha
    have : 0 < η.real t.extra := ENNReal.toReal_pos pb (P.finite _ bb)
    exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have h0 : μ (miss t.rest) ≠ 0 := by
    rw [P.avoid mr br]
    exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have e0 : {X | t.success X} = (C ∩ D) ∩ miss t.rest :=
    Set.ext fun _ => and_assoc.symm
  have ca {A : Set E} (h : t.base ⊆ A) (X : Config E) :
      cut A X ∈ C ↔ X ∈ C := by simp only [C,mem_preimage,cut_cut h]
  have cb {A : Set E} (h : t.extra ⊆ A) (X : Config E) :
      cut A X ∈ D ↔ X ∈ D := by simp only [D,mem_preimage,cut_count h]
  rw [e0,localized_product P (ma.union mb) mr disjoint_sdiff_right (mc.inter md)
    (measurable_miss mr br)
    (fun X => and_congr (ca subset_union_left X) (cb subset_union_right X))
    (fun X => by rw [in_miss_iff _ br,cut_count Subset.rfl,in_miss_iff _ br]),
    localized_product P ma mb t.disjoint mc md (ca Subset.rfl) (cb Subset.rfl)]
  exact mul_ne_zero (mul_ne_zero hc hd) h0

theorem occurrence (P : Poisson η a μ) (ha : 0 < a) :
    μ {X | ∃ q ∈ (p.sites X).pts, dist q S.o ≤ t.d} ≠ 0 :=
  ne_of_gt ((pos_of_ne_zero (t.success_positive P ha)).trans_le
    (measure_mono fun _ h => t.force h))

end Pattern
end Homogeneous
