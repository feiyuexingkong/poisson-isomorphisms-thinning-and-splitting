module

public import RelativeRecord
public import WordSample

@[expose] public section

/-!
# A common uniform record for all values of a node total

The same split of an output seed supplies the stream for every n.
The original seed, including the unused randomness in a degenerate
or empty sample, is recovered once n is known.
-/
open MeasureTheory MeasurableSpace Set Function Filter ProbabilityTheory
open scoped ENNReal ProbabilityTheory
noncomputable section
namespace UniversalPoisson.Codes

def splitCode : Code Unit (Stream × ℝ) (fun _ => streamLaw.prod unitLaw) := by
  let L := Kernel.const Unit (streamLaw.prod unitLaw)
  have : ∀ t, NullSingletonClass (L t) := by
    intro t
    rw [show L t = streamLaw.prod unitLaw from Kernel.const_apply _ _]
    infer_instance
  exact kernelCode L

def word (v : ℝ) : Stream := (splitCode.sample () v).1

theorem word_meas : Measurable word := (splitCode.sample_meas ()).fst

theorem word_law : unitLaw.map word = streamLaw := by
  change unitLaw.map (Prod.fst ∘ splitCode.sample ()) = streamLaw
  rw [← Measure.map_map measurable_fst (splitCode.sample_meas ()),splitCode.law]
  exact measurePreserving_fst.map_eq

variable {T X : Type*} [MeasurableSpace T] [MeasurableSpace X]

def observed (f : T × Stream → X) (t : T) : Measure X :=
  streamLaw.map (fun w => f (t,w))

structure Record (f : T × Stream → X) where
  put : T × X × ℝ → ℝ
  seed : T × ℝ → ℝ
  mp : Measurable put
  ms : Measurable seed
  law : ∀ t, ((observed f t).prod unitLaw).map (fun p => put (t,p)) = unitLaw
  back : ∀ t, ∀ᵐ p ∂(observed f t).prod unitLaw,
    f (t,word (put (t,p))) = p.1 ∧ seed (t,put (t,p)) = p.2

theorem has_record [StandardBorelSpace X] {f : T × Stream → X} (mf : Measurable f) :
    Nonempty (Record f) := by
  obtain ⟨E,B,me,mb,h⟩ := reversible_observation (Kernel.const T streamLaw) mf
  let g : T × X × ℝ → ℝ := fun p => splitCode.encode () (E p)
  let b : T × ℝ → ℝ := fun p => B (p.1,splitCode.sample () p.2)
  refine ⟨⟨g,b,(splitCode.encode_meas ()).comp me,
    mb.comp (measurable_fst.prodMk ((splitCode.sample_meas ()).comp measurable_snd)),?_,?_⟩⟩
  · intro t
    have hm : Measurable (fun p => E (t,p)) := me.comp measurable_prodMk_left
    change ((observed f t).prod unitLaw).map (splitCode.encode () ∘ fun p => E (t,p)) = _
    rw [← Measure.map_map (splitCode.encode_meas ()) hm]
    exact (congrArg (Measure.map (splitCode.encode ())) (h t).1).trans (splitCode.uniform ())
  · intro t
    have hm : Measurable (fun p => E (t,p)) := me.comp measurable_prodMk_left
    have hv : ∀ᵐ z ∂((observed f t).prod unitLaw).map (fun p => E (t,p)),
        splitCode.sample () (splitCode.encode () z) = z := by
      have he : ((observed f t).prod unitLaw).map (fun p => E (t,p)) =
          streamLaw.prod unitLaw := (h t).1
      rw [he]
      exact splitCode.value ()
    filter_upwards [(h t).2,ae_of_ae_map hm.aemeasurable hv] with p hp hv'
    change splitCode.sample () (g (t,p)) = E (t,p) at hv'
    unfold word b
    dsimp only
    rw [hv']
    exact hp

end UniversalPoisson.Codes
