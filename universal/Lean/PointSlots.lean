module

public import SlotAverage
public import WindowCode
public import Forest
public import IsoAt

@[expose] public section

/-!
# A measurable array of stable point slots

A slot is a point isolated in the small ball at its center. The tests
that identify all slots and their public data are unchanged when that
point is replaced by any other point in its ball. The coordinate code
is allowed to depend on the public data.
-/
open MeasureTheory Set Function ProbabilityTheory Bornology Metric
open scoped NNReal ENNReal
noncomputable section
namespace UniversalPoisson.Sites
open Codes Config

variable {E H T I : Type*} [MetricSpace E] [MeasurableSpace E]
  [MeasurableSpace H] [MeasurableSpace T]

structure Slots (η : Measure E) (I H T : Type*) [MeasurableSpace H] [MeasurableSpace T] where
  good : Set (Config E)
  good_meas : MeasurableSet good
  publicData : Config E → H
  data_meas : Measurable publicData
  point : I → Config E → E
  point_meas : ∀ i, Measurable (point i)
  key : I → H → T
  key_meas : ∀ i, Measurable (key i)
  center : T → E
  cells : Cells η (inner ∘ center)
  codec : Code T E (fun t => normalized η (inner (center t)))
  slot : ∀ x ∈ good, ∀ i,
    x.pts ∩ inner (center (key i (publicData x))) = {point i x}
  stable : ∀ x ∈ good, ∀ i, ∀ w ∈ inner (center (key i (publicData x))),
    let y := Config.move x (point i x) w
    y ∈ good ∧ publicData y = publicData x ∧ point i y = w ∧
      ∀ j, j ≠ i → point j y = point j x
  identify : ∀ x ∈ good, ∀ y ∈ good, publicData x = publicData y →
    (∀ i, point i x = point i y) → x = y

namespace Slots
variable {η : Measure E} (s : Slots η I H T)

def label (x : Config E) (i : I) := s.key i (s.publicData x)
def place (i : I) (x : Config E) := s.center (s.label x i)
def marks (x : Config E) (i : I) := s.codec.encode (s.label x i) (s.point i x)

theorem marks_meas : Measurable s.marks :=
  Measurable.of_eval fun i => s.codec.me.comp
    (((s.key_meas i).comp s.data_meas).prodMk (s.point_meas i))

theorem belongs {x : Config E} (hx : x ∈ s.good) (i : I) :
    s.point i x ∈ x.pts ∩ inner (s.place i x) := by
  change _ ∈ _ ∩ inner (s.center (s.key i (s.publicData x)))
  rw [s.slot x hx i]
  exact mem_singleton _

variable [SecondCountableTopology E] [OpensMeasurableSpace E] [StandardBorelSpace E]
    [Nonempty E] [SFinite η] [NullSingletonClass η]
    {r : ℝ≥0} {μ : Measure (Config E)} (P : Poisson η r μ)

omit [SecondCountableTopology E] [StandardBorelSpace E] [Nonempty E] [SFinite η]
    [NullSingletonClass η] in
theorem normalized_mem (b : E) :
    ∀ᵐ w ∂normalized η (inner b), w ∈ inner b := by
  have h : ∀ᵐ w ∂η.restrict (inner b), w ∈ inner b := ae_restrict_mem measurableSet_ball
  rw [ae_iff] at h ⊢
  rw [normalized,smul_apply,h,smul_zero]

include P
theorem test (i : I) {U D : Set (Config E)} (mu : MeasurableSet U)
    (md : MeasurableSet D) (sub : U ⊆ s.good)
    (inv : ∀ x ∈ U, ∀ w ∈ inner (s.place i x), Config.move x (s.point i x) w ∈ U)
    {p : ℝ≥0∞} (hp : p ≠ ∞)
    (law : ∀ x ∈ U, normalized η (inner (s.place i x))
      (Config.move x (s.point i x) ⁻¹' D) = p) :
    μ (U ∩ D) = μ U * p := by
  refine P.average mu md (s.point_meas i) (c := s.place i)
    (fun x hx => (s.belongs (sub hx) i).1) (fun x hx => (s.belongs (sub hx) i).2)
    ?_ ?_ hp ?_
  · intro x hx w hw ha
    have h : w ∈ x.pts ∩ inner (s.center (s.key i (s.publicData x))) := ⟨ha,hw⟩
    rw [s.slot x (sub hx) i] at h
    exact h
  · intro x hx w hw
    obtain ⟨_,he,hz,_⟩ := s.stable x (sub hx) i w hw
    exact ⟨inv _ hx _ hw,hz,congrArg (s.center ∘ s.key i) he⟩
  · intro x hx
    have h := law x hx
    have mm : Measurable (Config.move x (s.point i x)) :=
      add_meas.comp (measurable_const.prodMk measurable_id)
    have ne : η (inner (s.place i x)) ≠ 0 := s.cells.pos (s.label x i)
    have nt : η (inner (s.place i x)) ≠ ∞ := s.cells.finite (s.label x i)
    rw [normalized,smul_apply,smul_eq_mul,Measure.restrict_apply (mm md),inter_comm] at h
    rw [← h,← mul_assoc,ENNReal.mul_inv_cancel ne nt,one_mul]

theorem one_mark (i : I) {U : Set (Config E)} (mu : MeasurableSet U)
    (sub : U ⊆ s.good)
    (inv : ∀ x ∈ U, ∀ w ∈ inner (s.place i x), Config.move x (s.point i x) w ∈ U)
    {B : Set ℝ} (mb : MeasurableSet B) :
    μ (U ∩ (fun x => s.marks x i) ⁻¹' B) = μ U * unitLaw B := by
  have m : Measurable (fun x => s.marks x i) := (measurable_pi_apply i).comp s.marks_meas
  apply s.test P i mu (m mb) sub inv (measure_ne_top _ _)
  intro x hx
  let t := s.label x i
  rw [← s.codec.uniform t,Measure.map_apply (s.codec.encode_meas t) mb]
  apply measure_congr
  have sup : ∀ᵐ w ∂normalized η (inner (s.place i x)), w ∈ inner (s.place i x) :=
    normalized_mem _
  filter_upwards [sup] with w hw
  obtain ⟨_,he,hz,_⟩ := s.stable x (sub hx) i w hw
  simp only [mem_preimage,marks,label,t,he,hz]

end Slots
end UniversalPoisson.Sites
