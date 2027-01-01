module

public import LabelLaw
public import PairRule

@[expose] public section

/-!
# Products of labelled mixtures and the same-label event
-/
open MeasureTheory Set Filter
open scoped ENNReal Classical
noncomputable section
namespace EquivariantThinning
namespace Label

variable {I S : Type*} {w : I → ℝ}

def squareWeights (w : I → ℝ) (p : I × I) := w p.1 * w p.2

lemma Weights.product (hw : Weights w) : Weights (squareWeights w) := by
  have h : Summable (squareWeights w) :=
    hw.total.summable.mul_of_nonneg hw.total.summable hw.nonneg hw.nonneg
  refine ⟨fun p => mul_nonneg (hw.nonneg _) (hw.nonneg _),?_⟩
  have a : ∑' p, squareWeights w p = 1 := by
    rw [h.tsum_prod]
    simp only [squareWeights,hw.total.summable.tsum_mul_left,hw.total.tsum_eq,mul_one]
  exact a ▸ h.hasSum

variable [MeasurableSpace S] {μ : I → Measure S}

def paired (μ : I → Measure S) (p : I × I) := (μ p.1).prod (μ p.2)

instance paired_prob [∀ i, IsProbabilityMeasure (μ i)] (p : I × I) :
    IsProbabilityMeasure (paired μ p) := by unfold paired; infer_instance

lemma mix_pair [Countable I] [∀ i, IsProbabilityMeasure (μ i)] (hw : Weights w) :
    (mix w μ).prod (mix w μ) = mix (squareWeights w) (paired μ) := by
  have h (i) : SFinite (ENNReal.ofReal (w i) • μ i) := by infer_instance
  unfold mix
  rw [Measure.prod_sum]
  refine congrArg Measure.sum (funext fun p => ?_)
  rw [Measure.prod_smul_left,Measure.prod_smul_right,smul_smul,squareWeights,
    ENNReal.ofReal_mul (hw.nonneg _)]
  rfl

lemma mix_pair_real [Countable I] [∀ i, IsProbabilityMeasure (μ i)] (hw : Weights w)
    {A : Set (S × S)} (m : MeasurableSet A) :
    ((mix w μ).prod (mix w μ)).real A =
      ∑' i, ∑' j, w i * w j * ((μ i).prod (μ j)).real A := by
  rw [mix_pair hw,mix_real hw.product m,(mix_prob_sum (μ := paired μ) hw.product A).tsum_prod]
  rfl

variable {L : Type*} [MeasurableSpace L] {l : I → L} {ν : Measure S}

def labelled (l : I → L) (ν : Measure S) (i : I) : Measure (L × S) :=
  ν.map (Prod.mk (l i))

def law (l : I → L) (ν : Measure S) (w : I → ℝ) := mix w (labelled l ν)

lemma attach (l : I → L) (ν : Measure S) (i : I) :
    MeasurePreserving (Prod.mk (l i)) ν (labelled l ν i) :=
  ⟨measurable_const.prodMk measurable_id,rfl⟩

instance labelled_prob [IsProbabilityMeasure ν] (l : I → L) (i : I) :
    IsProbabilityMeasure (labelled l ν i) :=
  (Measure.isProbabilityMeasure_map_iff (attach l ν i).measurable.aemeasurable).mpr inferInstance

theorem law_probability [IsProbabilityMeasure ν] (l : I → L) (hw : Weights w) :
    IsProbabilityMeasure (law l ν w) := mix_probability hw

theorem law_diffuse [Countable I] [MeasurableSingletonClass L] [MeasurableSingletonClass S]
    [NullSingletonClass ν] (l : I → L) (w : I → ℝ) :
    NullSingletonClass (law l ν w) := by
  have h (i : I) : NullSingletonClass (labelled l ν i) := by
    constructor
    rintro ⟨t,x⟩
    rw [← (attach l ν i).measure_preimage (measurableSet_singleton _).nullMeasurableSet]
    exact measure_mono_null (fun y hy => congrArg Prod.snd (show (l i,y) = (t,x) from hy))
      (measure_singleton x)
  exact mix_diffuse _

def same (L S : Type*) := {p : (L × S) × L × S | p.1.1 = p.2.1}

lemma same_meas [MeasurableEq L] : MeasurableSet (same L S) :=
  measurableSet_eq_fun (measurable_fst.comp measurable_fst)
    (measurable_fst.comp measurable_snd)

lemma same_pair [MeasurableEq L] [IsProbabilityMeasure ν] (hl : Function.Injective l) (i j : I) :
    ((labelled l ν i).prod (labelled l ν j)).real (same L S) = if j = i then 1 else 0 := by
  rw [← ((attach l ν i).prod (attach l ν j)).measureReal_preimage same_meas.nullMeasurableSet]
  by_cases h : j = i
  · subst j
    simp [same,preimage,Measure.real]
  · have ne : l i ≠ l j := fun e => h (hl e).symm
    simp [same,preimage,h,ne,Measure.real]

lemma same_mass [Countable I] [MeasurableEq L] [IsProbabilityMeasure ν]
    (hl : Function.Injective l) (hw : Weights w) :
    ((law l ν w).prod (law l ν w)).real (same L S) = energy w := by
  rw [law,mix_pair_real hw same_meas]
  refine tsum_congr fun i => ?_
  simp [same_pair hl,mul_ite,sq]

end Label
end EquivariantThinning
