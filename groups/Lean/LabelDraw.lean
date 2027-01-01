module

public import ThreeWindow

@[expose] public section

/-!
# Independent thinning by a mark

For an arbitrary finite or countably infinite collection of positive
rates with finite sum, one uniform real supplies a discrete label and
a new independent uniform mark. No ordering of the labels is needed.
-/

open MeasureTheory Set Filter Function ProbabilityTheory
open UniversalPoisson.Codes
open scoped ENNReal

noncomputable section
namespace PoissonGroups
namespace Labels

variable {I : Type*} {w : I → ℝ} {r : ℝ}

structure Draw (w : I → ℝ) (r : ℝ) where
  label : ℝ → I
  mark : ℝ → ℝ
  measurable : ∀ i, MeasurableSet {u | label u = i}
  mm : Measurable mark
  law : ∀ i (D : Set ℝ), MeasurableSet D →
    unitLaw {u | label u = i ∧ mark u ∈ D} = ENNReal.ofReal (w i / r) * unitLaw D



lemma total_pos [Nonempty I] (pos : ∀ i, 0 < w i) (hs : HasSum w r) : 0 < r := by
  obtain ⟨i⟩ := ‹Nonempty I›
  rw [← hs.tsum_eq]
  exact (pos i).trans_le (hs.summable.le_tsum i (fun j _ => (pos j).le))

section
variable [MeasurableSpace I] [MeasurableSingletonClass I]

def mix (w : I → ℝ) (r : ℝ) : Measure I :=
  Measure.sum fun i => ENNReal.ofReal (w i / r) • Measure.dirac i

omit [MeasurableSingletonClass I] in
lemma mix_probability (pos : ∀ i, 0 < w i) (hs : HasSum w r) (hr : 0 < r) :
    IsProbabilityMeasure (mix w r) := by
  constructor
  rw [mix,Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply,smul_eq_mul,measure_univ,mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => (div_pos (pos i) hr).le)
    (hs.div_const r).summable,(hs.div_const r).tsum_eq,div_self hr.ne',ENNReal.ofReal_one]

lemma mix_singleton (w : I → ℝ) (r : ℝ) (i : I) :
    mix w r {i} = ENNReal.ofReal (w i / r) := by
  rw [mix,Measure.sum_apply _ (measurableSet_singleton _),tsum_eq_single i]
  · simp
  intro j h
  simp [h]

end

theorem draw [Countable I] [Nonempty I] (pos : ∀ i, 0 < w i) (hs : HasSum w r) :
    Nonempty (Draw w r) := by
  let : MeasurableSpace I := ⊤
  have : MeasurableSingletonClass I := ⟨fun _ => trivial⟩
  have := mix_probability pos hs (total_pos pos hs)
  let ν := (mix w r).prod unitLaw
  have : ∀ t : Unit, NullSingletonClass (Kernel.const Unit ν t) := by
    intro t
    rw [Kernel.const_apply]
    unfold ν
    infer_instance
  let C := kernelCode (Kernel.const Unit ν)
  have mp : MeasurePreserving (C.sample ()) unitLaw ν := ⟨C.sample_meas (),C.law ()⟩
  refine ⟨⟨fun u => (C.sample () u).1,fun u => (C.sample () u).2,
    fun i => mp.measurable.fst (measurableSet_singleton i),mp.measurable.snd,?_⟩⟩
  intro i D md
  change unitLaw (C.sample () ⁻¹' ({i} ×ˢ D)) = _
  rw [mp.measure_preimage ((measurableSet_singleton _).prod md).nullMeasurableSet]
  unfold ν
  rw [Measure.prod_prod,mix_singleton]

end Labels
end PoissonGroups
