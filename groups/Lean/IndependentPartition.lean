module

public import MetricLabelLaw

@[expose] public section

/-!
# Finitary partitions with one exceptional color
-/

open MeasureTheory MeasurableSpace Set Filter Function TopologicalSpace Metric Bornology
open UniversalPoisson UniversalPoisson.Config FinitePoissonSplitting
open scoped ENNReal NNReal

noncomputable section
namespace Homogeneous
open IIDCloud
variable {E : Type*} [MetricSpace E] [MeasurableSpace E] {η : Measure E}
open UniversalPoisson.Codes (unitLaw)
open PoissonGroups.Labels

variable {I : Type*} {w : I → ℝ≥0} {b : ℝ≥0}
  {S : Scene η} {Y : MarkedMap E} {μ : Measure (Config E)}


variable {a : ℝ≥0} {W : I → MarkedMap E}

def Partition (Y : MarkedMap E) (W : I → MarkedMap E) :=
  ∀ X z, (z ∈ X.pts ↔ present Y X z ∨ ∃ i, present (W i) X z) ∧
    (present Y X z → ¬ ∃ i, present (W i) X z) ∧
    ∀ i j, present (W i) X z → present (W j) X z → i = j

def agreeAll (Y : MarkedMap E) (W : I → MarkedMap E) (x : E) (s : ℝ)
    (X Z : Config E) := agrees Y x s X Z ∧ ∀ i, agrees (W i) x s X Z

structure IndependentPartition (S : Scene η) (a b : ℝ≥0) (w : I → ℝ≥0)
    (Y : MarkedMap E) (W : I → MarkedMap E) : Prop where
  first : Painted S Y
  marked : ∀ i, Painted S (W i)
  parts : Partition Y W
  law : ∀ {μ : Measure (Config E)}, Poisson η (a+b) μ →
    Poisson (η.prod unitLaw) a (μ.map Y) ∧ Independent η w μ W ∧
    (∀ᵐ X ∂μ, ∀ x : E, ∀ s : ℝ, ∃ D : ℝ, ∀ X', Agree x D X X' →
      agreeAll Y W x s X X') ∧
    ∃ R : Config E → ℝ, VolumeTail S μ R ∧
      ∀ᵐ X ∂μ, ∀ X', Agree S.o (R X) X X' → agreeAll Y W S.o 1 X X'

variable [BorelSpace E] [ProperSpace E] [NoncompactSpace E]
  [IsFiniteMeasureOnCompacts η] [η.IsOpenPosMeasure] [NullSingletonClass η]

theorem independent_partition [Countable I] [Nonempty I] (F : FrameFamily S)
    (ha : 0 < a) (hw : ∀ i, 0 < w i)
    (hs : HasSum (fun i => (w i:ℝ)) (b:ℝ)) :
    ∃ Y W, IndependentPartition S a b w Y W := by
  have hp (i) := NNReal.coe_pos.mpr (hw i)
  have hb := NNReal.coe_pos.mp (total_pos hp hs)
  obtain ⟨Y,Z,h⟩ := homogeneous F ha hb
  obtain ⟨d⟩ := draw hp hs
  refine ⟨Y,h.second.relabel d,h.first,h.second.colored d,?_,?_⟩
  · intro X z
    obtain ⟨h1,h2⟩ := h.parts X z
    obtain ⟨h3,h4⟩ := h.second.divide d X z
    exact ⟨by rwa [← h3],fun a b => h2 a (h3.mpr b),h4⟩
  intro μ P
  obtain ⟨hy,hz,hf,R,tail,hr⟩ := h.law P
  refine ⟨hy,h.second.independent d hz hb hw,?_,R,tail,?_⟩
  · filter_upwards [hf] with X hx x s
    obtain ⟨D,hd⟩ := hx x s
    exact ⟨D,fun X' e => ⟨(hd X' e).1,fun i =>
      h.second.respects d i (hd X' e).2⟩⟩
  filter_upwards [hr] with X hx X' e
  exact ⟨(hx X' e).1,fun i => h.second.respects d i (hx X' e).2⟩

end Homogeneous
