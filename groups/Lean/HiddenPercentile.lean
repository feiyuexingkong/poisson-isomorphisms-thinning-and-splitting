module

public import HiddenKey

@[expose] public section

/-!
# A frame-invariant uniform from the small sample

Only the distribution of the encoded sample is used. Carrying the
reference frame and the sample by the same symmetry preserves both
the code and its distribution, including at exceptional inputs.
-/

open MeasureTheory Set Filter Function IIDCloud EquivariantThinning.Cube
open UniversalPoisson.Codes FinitePoissonSplitting
open scoped ENNReal

noncomputable section
namespace PoissonGroups
namespace Binary

open ProbabilityTheory

theorem percentile_uniform (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    MeasurePreserving (cdf μ) μ unitLaw := by
  let K := Kernel.const Unit μ
  have : ∀ t, NullSingletonClass (K t) := by
    intro t
    rw [show K t = μ from Kernel.const_apply _ _]
    infer_instance
  have h : unitLaw.map (quantile μ) = μ := quantile_law K ()
  have mq : Measurable (quantile μ) :=
    (quantile_joint K).comp ((measurable_const (a := ())).prodMk measurable_id)
  have e : cdf μ ∘ quantile μ =ᵐ[unitLaw] id :=
    unit_seed.mono fun _ hx => (quantile_facts μ hx).1
  refine ⟨(cdf_cont μ).measurable,?_⟩
  exact (congrArg (Measure.map (cdf μ)) h.symm).trans (by
    rw [Measure.map_map (cdf_cont μ).measurable mq,Measure.map_congr e,Measure.map_id])

variable {S T : Type*} [MeasurableSpace S] [StandardBorelSpace S]
  [MeasurableSpace T] (ν : Measure S) {n : ℕ}

def percentile (n : ℕ) (f : S → ℝ) (X : Cloud S) :=
  ((iid ν n).map sample).real {Y | value f Y ≤ value f X}

variable [IsProbabilityMeasure ν]

lemma percentile_meas (n : ℕ) {f : T → S → ℝ} (mf : Measurable (uncurry f)) :
    Measurable (fun p : T × Cloud S => percentile ν n (f p.1) p.2) := by
  have h := value_param mf
  have m : MeasurableSet {p : (T × Cloud S) × Cloud S |
      value (f p.1.1) p.2 ≤ value (f p.1.1) p.1.2} :=
    measurableSet_le (h.comp (measurable_fst.fst.prodMk measurable_snd)) (h.comp measurable_fst)
  exact (measurable_measure_prodMk_left (ν := (iid ν n).map sample) m).ennreal_toReal

lemma move_original (g : S ≃ᵐ S) (hg : MeasurePreserving g ν ν) (k : ℕ) :
    MeasurePreserving (Cloud.move g) ((iid ν k).map sample) ((iid ν k).map sample) := by
  have m : Measurable (Cloud.move g) := by
    apply IIDCloud.measurable_iff.mpr
    intro n
    have h : Measurable (fun x : Tuple S n => g ∘ x) :=
      Measurable.of_eval fun i => g.measurable.comp (measurable_pi_apply i)
    have e : Cloud.move g ∘ sample (n := n) = sample ∘ (fun x => g ∘ x) :=
      funext fun x => (move_sample g x).symm
    rw [e]
    exact measurable_sample.comp h
  have h : MeasurePreserving (fun x : Tuple S k => g ∘ x) (iid ν k) (iid ν k) :=
    measurePreserving_pi (fun _ => ν) (fun _ => ν) (f := fun _ => g) (fun _ => hg)
  have e : Cloud.move g ∘ sample (n := k) = sample ∘ (fun x => g ∘ x) :=
    funext fun x => (move_sample g x).symm
  exact ⟨m,by rw [Measure.map_map m measurable_sample,e,
    ← Measure.map_map measurable_sample h.measurable,h.map_eq]⟩

lemma percentile_move (g : S ≃ᵐ S) (hg : MeasurePreserving g ν ν)
    (k : ℕ) {f h : S → ℝ} (mh : Measurable h) (e : ∀ x, h (g x) = f x)
    (X : Cloud S) :
    percentile ν k h (X.move g) = percentile ν k f X := by
  let D := {Y | value h Y ≤ value h (X.move g)}
  have mD : MeasurableSet D := measurableSet_le (value_meas mh) measurable_const
  have eq : Cloud.move g ⁻¹' D = {Y | value f Y ≤ value f X} := by
    ext Y
    simp only [mem_preimage,mem_ofPred_eq,D,value,recode_move g e]
  unfold percentile
  rw [← eq]
  exact ((move_original ν g hg k).measureReal_preimage mD.nullMeasurableSet).symm

variable [NullSingletonClass ν]

theorem percentile_mp {f : S → ℝ} (mf : Measurable f) (hf : Injective f) (hn : 0 < n) :
    MeasurePreserving (fun u => percentile ν n f (draw ν n u)) unitLaw unitLaw := by
  let μ := ((iid ν n).map sample).map (value f)
  have : NullSingletonClass μ := diffuse_value ν mf hf hn
  have : IsProbabilityMeasure ((iid ν n).map sample) :=
    (Measure.isProbabilityMeasure_map_iff measurable_sample.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (value_meas mf).aemeasurable).mpr inferInstance
  have a : MeasurePreserving (value f) ((iid ν n).map sample) μ := ⟨value_meas mf,rfl⟩
  have q := ((percentile_uniform μ).comp a).comp (draw_mp ν n)
  have e : percentile ν n f = cdf μ ∘ value f := by
    funext X
    rw [comp_apply,cdf,measureReal_def,show μ = ((iid ν n).map sample).map (value f) from rfl,
      Measure.map_apply (value_meas mf) measurableSet_Iic]
    rfl
  rw [e]
  exact q

end Binary
end PoissonGroups
