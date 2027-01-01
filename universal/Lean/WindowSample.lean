module

public import ConfigStandard
public import LayerLaw

@[expose] public section

/-!
# Ordered iid representation of the finite-window count layers

Conditioning on a count in a window with positive reference mass
produces a sample from the normalized restriction, including n = 0.
The proof works at intensity zero as well.
-/
open MeasureTheory Set Filter Function Bornology
open scoped ENNReal NNReal
noncomputable section
namespace UniversalPoisson
open Config

variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [MeasurableEq E]

def draw {n : ℕ} : (Fin n → E) → Config E := ofCloud ∘ IIDCloud.sample

theorem draw_meas {n : ℕ} : Measurable (draw (E := E) (n := n)) :=
  measurable_ofCloud.comp IIDCloud.measurable_sample

omit [MeasurableSpace E] [MeasurableEq E] in
theorem mem_draw {n : ℕ} {w : Fin n → E} (hw : Injective w) {z : E} :
    z ∈ (draw w).pts ↔ ∃ i, w i = z :=
  IIDCloud.mem_sample hw

theorem draw_avoid (ν : Measure E) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (n : ℕ) {B : Set E} (hb : MeasurableSet B) (bb : IsBounded B) :
    (IIDCloud.iid ν n).map draw (miss B) = (ν Bᶜ)^n := by
  have he : draw ⁻¹' miss B =ᵐ[IIDCloud.iid ν n] Set.univ.pi (fun _ => Bᶜ) := by
    filter_upwards [IIDCloud.ae_injective ν n] with w hw
    simp only [mem_preimage,in_miss,eq_empty_iff_forall_notMem,mem_inter_iff,mem_draw hw,
      Set.mem_pi,mem_univ,true_implies,mem_compl_iff]
    constructor
    · exact fun h i hi => h (w i) ⟨⟨i,rfl⟩,hi⟩
    · rintro h a ⟨⟨i,rfl⟩,ha⟩
      exact h i ha
  rw [Measure.map_apply draw_meas (measurable_miss hb bb),measure_congr he]
  simp [IIDCloud.iid,Measure.pi_pi]

variable {η : Measure E} {r : ℝ≥0} {μ : Measure (Config E)} {A : Set E}

def normalized (η : Measure E) (A : Set E) : Measure E := (η A)⁻¹ • η.restrict A

omit [MetricSpace E] [MeasurableEq E] in
theorem normalized_probability (h : η A ≠ 0) (ht : η A ≠ ∞) :
    IsProbabilityMeasure (normalized η A) := by
  constructor
  rw [normalized,smul_apply,Measure.restrict_apply_univ,smul_eq_mul,
    ENNReal.inv_mul_cancel h ht]

omit [MetricSpace E] [MeasurableEq E] in
theorem normalized_compl (h : η A ≠ 0) (ht : η A ≠ ∞)
    {B : Set E} (hb : MeasurableSet B) :
    normalized η A Bᶜ = ENNReal.ofReal (η.real (A \ B) / η.real A) := by
  have hpos : 0 < η.real A := ENNReal.toReal_pos h ht
  have hs : η (A \ B) ≠ ∞ := ne_top_of_le_ne_top ht (measure_mono sdiff_subset)
  rw [normalized,smul_apply,Measure.restrict_apply hb.compl,smul_eq_mul,
    inter_comm,← Set.sdiff_eq, ENNReal.ofReal_div_of_pos hpos]
  rw [measureReal_def,measureReal_def,ENNReal.ofReal_toReal ht,ENNReal.ofReal_toReal hs,
    div_eq_mul_inv,mul_comm]

theorem Poisson.layer_iid [NullSingletonClass η] (P : Poisson η r μ)
    (ha : MeasurableSet A) (ba : IsBounded A) (h : η A ≠ 0) (n : ℕ) :
    layer μ A n = μ (count A ⁻¹' {n}) • (IIDCloud.iid (normalized η A) n).map draw := by
  have ht := P.finite A ba
  have := P.prob
  have := normalized_probability h ht
  have : NullSingletonClass (normalized η A) := by
    constructor
    intro z
    rw [normalized,smul_apply,smul_eq_mul,Measure.restrict_apply (measurableSet_singleton _)]
    have hz : η ({z} ∩ A) = 0 := measure_mono_null inter_subset_left (measure_singleton z)
    rw [hz,mul_zero]
  have : IsFiniteMeasure (layer μ A n) := by unfold layer; infer_instance
  have hp : η.real A ≠ 0 := (ENNReal.toReal_pos h ht).ne'
  apply law_ext
  intro B hb bb
  rw [P.layer_miss ha ba hb bb n,smul_apply,smul_eq_mul,draw_avoid _ n hb bb,
    normalized_compl h ht hb,P.mass ha ba n,Poisson.density,← ENNReal.ofReal_pow
    (by positivity : 0 ≤ η.real (A \ B) / η.real A)]
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [div_pow,mul_pow (r:ℝ) (η.real A)]
  field_simp

end UniversalPoisson
