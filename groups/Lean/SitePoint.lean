module

public import RenewOne

@[expose] public section

/-!
# Encoding each singleton in its own frame by a uniform real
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
variable [BorelSpace E] [ProperSpace E] {A B : Config E} {z : E} {V : Set (Cloud E)}

open UniversalPoisson.Codes
open ProbabilityTheory
variable [η.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts η] [NullSingletonClass η]


def key : Code Unit E (fun _ => p.refLaw) := by
  have : Nonempty E := ⟨p.w⟩
  have : ∀ t, NullSingletonClass (Kernel.const Unit p.refLaw t) := by
    intro t
    rw [Kernel.const_apply]
    infer_instance
  exact kernelCode (Kernel.const Unit p.refLaw)

def seed (X : Config E) (q : E) : ℝ :=
  p.key.encode () (uniquePoint p.w (p.box X q))

open scoped Classical in
def sourcePoint (u : ℝ) :=
  if p.key.sample () u ∈ closedBall p.w r then p.key.sample () u else p.w

lemma source_mem (u : ℝ) : p.sourcePoint u ∈ closedBall p.w r := by
  unfold sourcePoint
  split
  · assumption
  exact mem_closedBall_self p.hr.le

lemma source_meas : Measurable p.sourcePoint :=
  Measurable.ite ((p.key.sample_meas ()) measurableSet_closedBall)
    (p.key.sample_meas ()) measurable_const

lemma source_eq :
    p.sourcePoint =ᵐ[unitLaw] p.key.sample () := by
  have he : ∀ᵐ z ∂p.refLaw, z ∈ closedBall p.w r := by
    rw [ae_iff,show {x | x ∉ closedBall p.w r} = (closedBall p.w r)ᶜ from rfl,
      refLaw,onSet,PoissonGroups.Config.inside,smul_apply,smul_eq_mul,
      Measure.restrict_apply measurableSet_closedBall.compl]
    simp
  rw [← show unitLaw.map (p.key.sample ()) = p.refLaw from p.key.law ()] at he
  filter_upwards [ae_of_ae_map (p.key.sample_meas ()).aemeasurable he] with u hu
  exact ite_eq_left hu

lemma source_mp : MeasurePreserving p.sourcePoint unitLaw p.refLaw :=
  ⟨p.source_meas,(Measure.map_congr p.source_eq).trans (p.key.law ())⟩

lemma source_key : ∀ᵐ u ∂unitLaw, p.key.encode () (p.sourcePoint u) = u := by
  filter_upwards [p.source_eq,p.key.seed ()] with u h k
  rwa [h]

lemma seed_meas {T : Type*} [MeasurableSpace T] {f : T → Config E} {g : T → E}
    (mf : Measurable f) (mg : Measurable g) :
    Measurable (fun t => p.seed (f t) (g t)) :=
  (p.key.encode_meas ()).comp ((unique_meas p.w).comp (p.box_meas mf mg))

lemma alone_pos {a : ℝ≥0} (ha : 0 < a) :
    process p.refLaw (p.mass a) alone ≠ 0 := by
  rw [alone_mass]
  exact (ENNReal.ofReal_pos.mpr
    (mul_pos (Real.exp_pos _) (p.mass_pos (NNReal.coe_pos.mpr ha)))).ne'


end Layout
end Homogeneous
