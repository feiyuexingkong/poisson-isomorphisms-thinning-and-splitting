module

public import CodeUniformReal

-- Source: 同一映射的泊松同构/Lean/Quantile.lean. Only local import names changed.
@[expose] public section

/-! # A parameterized quantile with an inverse -/

open MeasureTheory Set Filter Function ProbabilityTheory
open scoped ENNReal Topology

noncomputable section
namespace UniversalPoisson
namespace Codes

def quantile (μ : Measure ℝ) (u : ℝ) : ℝ :=
  if 0 < u ∧ u < 1 then sInf {x | u ≤ cdf μ x} else 0

variable (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]

theorem quantile_facts {u : ℝ} (hu : 0 < u ∧ u < 1) :
    cdf μ (quantile μ u) = u ∧ ∀ x, (quantile μ u ≤ x ↔ u ≤ cdf μ x) := by
  let S := {x | u ≤ cdf μ x}
  have hc : IsClosed S := isClosed_le continuous_const (cdf_cont μ)
  obtain ⟨a,ha⟩ := ((cdf_bot μ).eventually (gt_mem_nhds hu.1)).exists
  obtain ⟨b,hb⟩ := ((cdf_top μ).eventually (lt_mem_nhds hu.2)).exists
  have hs : S.Nonempty := ⟨b,le_of_lt hb⟩
  have hl : BddBelow S :=
    ⟨a,fun x hx => le_of_not_gt fun h =>
      (not_lt_of_ge (show u ≤ cdf μ x from hx)) ((cdf_mono μ h.le).trans_lt ha)⟩
  let z := sInf S
  have hu' : u ≤ cdf μ z := hc.csInf_mem hs hl
  have he : cdf μ z = u := by
    refine le_antisymm (le_of_not_gt fun hz => ?_) hu'
    have hu'' : ∀ᶠ x in 𝓝[<] z, u < cdf μ x :=
      (cdf_cont μ).continuousWithinAt.tendsto.eventually (lt_mem_nhds hz)
    have hz' : ∀ᶠ x in 𝓝[<] z, x < z := self_mem_nhdsWithin
    obtain ⟨x,hx,hz⟩ := (hu''.and hz').exists
    exact not_lt_of_ge (csInf_le hl (show x ∈ S from hx.le)) hz
  rw [quantile, ite_eq_left hu]
  exact ⟨he,fun x => ⟨fun h => hu'.trans (cdf_mono μ h),
    fun hx => csInf_le hl (show x ∈ S from hx)⟩⟩

variable {T : Type*} [MeasurableSpace T]
  (K : Kernel T ℝ) [IsMarkovKernel K] [∀ a, NullSingletonClass (K a)]

theorem cdf_joint : Measurable fun z : T × ℝ => cdf (K z.1) z.2 := by
  have hc := measurable_uncurry_of_continuous_of_measurable
    (u := fun x a => cdf (K a) x) (fun a => cdf_cont (K a))
    (fun _ => (K.measurable_coe measurableSet_Iic).ennreal_toReal)
  exact hc.comp measurable_swap

theorem quantile_joint : Measurable fun z : T × ℝ => quantile (K z.1) z.2 := by
  apply measurable_of_Iic
  intro x
  let S := {z : T × ℝ | 0 < z.2 ∧ z.2 < 1}
  have ms : MeasurableSet S := measurable_snd measurableSet_Ioo
  have he : (fun z : T × ℝ => quantile (K z.1) z.2) ⁻¹' Iic x =
      (S ∩ {z | z.2 ≤ cdf (K z.1) x}) ∪
      (Sᶜ ∩ (fun _ : T × ℝ => (0:ℝ)) ⁻¹' Iic x) := by
    ext z
    by_cases hu : 0 < z.2 ∧ z.2 < 1
    · have hz : z ∈ S := hu
      simp only [mem_preimage,mem_Iic,mem_union,mem_inter_iff,mem_compl_iff,hz,
        mem_ofPred_eq, (quantile_facts (K z.1) hu).2 x]
      tauto
    · have hz : z ∉ S := hu
      simp only [mem_preimage,mem_Iic,mem_union,mem_inter_iff,mem_compl_iff,hz,
        quantile,ite_eq_right hu]
      tauto
  rw [he]
  exact (ms.inter (measurableSet_le measurable_snd
    ((K.measurable_coe (measurableSet_Iic (a:=x))).ennreal_toReal.comp measurable_fst))).union
    (ms.compl.inter (measurable_const measurableSet_Iic))

theorem quantile_law (a : T) : unitLaw.map (quantile (K a)) = K a := by
  apply Measure.ext_of_Iic
  intro x
  have m : Measurable (quantile (K a)) := (quantile_joint K).comp
    (measurable_const.prodMk measurable_id)
  rw [Measure.map_apply m measurableSet_Iic]
  have he : quantile (K a) ⁻¹' Iic x =ᵐ[unitLaw] Iic (cdf (K a) x) := by
    filter_upwards [unit_seed] with u hu
    exact (quantile_facts (K a) hu).2 x
  rw [measure_congr he,unit_cdf (cdf_bounds (K a) x).2,cdf]
  exact ofReal_measureReal (measure_ne_top _ _)

end Codes
end UniversalPoisson
