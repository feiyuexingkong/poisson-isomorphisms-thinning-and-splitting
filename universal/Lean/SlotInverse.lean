module

public import SlotLaw
public import CombineSteps

@[expose] public section

/-!
# One version of the mark decoder at all rates

The good set includes the pointwise inverse identities for all the
individual coordinate codes. Both it and the reconstruction function
are chosen before any input intensity is specified.
-/
open MeasureTheory Set Function Filter ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
namespace UniversalPoisson

theorem decode_on {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [MeasurableSpace.CountablySeparated Y] [Nonempty X]
    {F : X → Y} (m : Measurable F) {S : Set X} (ms : MeasurableSet S)
    (h : InjOn F S) :
    ∃ d : Y → X, Measurable d ∧ ∀ x ∈ S, d (F x) = x := by
  cases S.eq_empty_or_nonempty with
  | inl he =>
    exact ⟨fun _ => Classical.ofNonempty,measurable_const,by simp [he]⟩
  | inr he =>
    have : Nonempty S := he.to_subtype
    let : StandardBorelSpace S := ms.standardBorel
    have e : MeasurableEmbedding (fun z : S => F z) :=
      (m.comp measurable_subtypeVal).measurableEmbedding
        (fun a b eq => Subtype.ext (h a.property b.property eq))
    exact ⟨fun y => (e.invFun y).val,measurable_subtypeVal.comp e.measurable_invFun,
      fun x hx => congrArg Subtype.val (e.leftInverse_invFun ⟨x,hx⟩)⟩

namespace Sites.Slots
open Codes Config UniversalPoisson.Tree

variable {E H T I : Type*} [MetricSpace E] [MeasurableSpace E]
    [MeasurableSpace H] [MeasurableSpace T] {η : Measure E} (s : Slots η I H T)

def display (x : Config E) : Public H I := (s.publicData x,s.marks x)

def valid : Set (Config E) :=
  {x | x ∈ s.good ∧ ∀ i, s.codec.sample (s.label x i) (s.marks x i) = s.point i x}

theorem display_meas : Measurable s.display := s.data_meas.prodMk s.marks_meas

theorem unique_display : InjOn s.display s.valid := by
  intro x hx y hy he
  have ha : s.publicData x = s.publicData y := congrArg Prod.fst he
  have hb : s.marks x = s.marks y := congrArg Prod.snd he
  apply s.identify _ hx.1 _ hy.1 ha
  intro i
  rw [← hx.2 i,← hy.2 i,hb,label,label,ha]

variable [Countable I] [StandardBorelSpace E]

theorem valid_meas : MeasurableSet s.valid := by
  have eq : s.valid = s.good ∩ ⋂ i, {x |
      s.codec.sample (s.label x i) (s.marks x i) = s.point i x} := by
    ext
    simp [valid]
  rw [eq]
  exact s.good_meas.inter (MeasurableSet.iInter fun i =>
    measurableSet_eq_fun (s.codec.ms.comp (((s.key_meas i).comp s.data_meas).prodMk
      ((measurable_pi_apply i).comp s.marks_meas))) (s.point_meas i))

variable [SecondCountableTopology E] [OpensMeasurableSpace E] [Nonempty E]
    [StandardBorelSpace H]

theorem has_decoder :
    ∃ G : Public H I → Config E, Measurable G ∧ ∀ x ∈ s.valid, G (s.display x) = x := by
  have : Nonempty (Config E) := ⟨ofCloud ∅⟩
  exact decode_on s.display_meas s.valid_meas s.unique_display

def restore := s.has_decoder.choose

theorem restore_meas : Measurable s.restore := s.has_decoder.choose_spec.1

theorem restore_valid {x : Config E} (hx : x ∈ s.valid) : s.restore (s.display x) = x :=
  s.has_decoder.choose_spec.2 _ hx

variable [SFinite η] [NullSingletonClass η] {r : ℝ≥0} {μ : Measure (Config E)}
    (P : Poisson η r μ) (g : ∀ᵐ x ∂μ, x ∈ s.good)

include P g

omit [StandardBorelSpace H] in
theorem ae_valid : ∀ᵐ x ∂μ, x ∈ s.valid := g.and (ae_all_iff.mpr (s.back P g))

theorem restore_iso :
    IsoAt ((μ.map s.publicData).prod (Forest.seeds I)) μ s.restore :=
  (s.slot_iso P g).reverse_of_left s.restore_meas
    ((s.ae_valid P g).mono fun _ hx => s.restore_valid hx)

end Sites.Slots
end UniversalPoisson
