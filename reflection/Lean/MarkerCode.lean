module

public import MarkerGlue
public import CutDensity
public import CodeCompression

@[expose] public section

/-! # Joint densities certify reversible coding conditional on a block total -/

open MeasureTheory Set Filter Function
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry.Marker

open RenewalSymmetry.Segment (Piece mk_meas front drop front_meas drop_meas product
  iid finite Colors select_meas halves combine halves_iid halves_meas combine_iid
  backward backward_meas backward_twice turn turn_preserves sigma_meas relabel reflected
  offset accumulated acc_step offset_step offset_zero offset_mono cover stitch stitch_point
  stitch_meas stitch_roll stitch_pos duration duration_meas mirror )


open ProbabilityTheory UniversalPoisson.Codes
open scoped ProbabilityTheory
open RenewalSymmetry.Segment (Compression diffuse_version compressFromCode)
variable {E : Type*} [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
    {s u : E → ℝ}

theorem encode_joint [StandardBorelSpace E] (ms : Measurable s) (mu : Measurable u)
    (h : μ.map (fun x => (s x,u x)) ≪ (volume : Measure ℝ).prod volume) :
    Nonempty (Compression μ s) := by
  obtain ⟨v,_⟩ := (show ∀ᵐ _x ∂μ, True from Eventually.of_forall fun _ => trivial).exists
  let : Nonempty E := ⟨v⟩
  let : IsProbabilityMeasure (μ.map s) := by
    constructor
    rw [Measure.map_apply ms .univ,preimage_univ,measure_univ]
  have first : (μ.map (fun x => (s x,u x))).fst = μ.map s := by
    rw [Measure.fst,Measure.map_map measurable_fst (ms.prodMk mu)]
    rfl
  have hd := Cut.conditional_ac h
  rw [first] at hd
  have eq : condDistrib u s μ =ᵐ[μ.map s] (μ.map (fun x => (s x,u x))).condKernel := by
    apply condDistrib_ae_eq_of_measure_eq_compProd_of_measurable ms mu
    exact (first ▸ ((μ.map (fun x => (s x,u x))).disintegrate
      (μ.map (fun x => (s x,u x))).condKernel)).symm
  have cp : condDistrib u s μ =ᵐ[μ.map s] (condDistrib id s μ).map u :=
    condDistrib_comp ms.aemeasurable measurable_id.aemeasurable mu
  have diffuse : ∀ᵐ t ∂μ.map s, NullSingletonClass (condDistrib id s μ t) := by
    filter_upwards [cp.symm.trans eq,hd] with t ht ha
    rw [Kernel.map_apply _ mu] at ht
    have ac : (condDistrib id s μ t).map u ≪ volume := by rw [ht];exact ha
    constructor
    intro x
    have hzero : (condDistrib id s μ t) (u ⁻¹' {u x}) = 0 := by
      rw [← Measure.map_apply mu (measurableSet_singleton _)]
      exact ac (measure_singleton _)
    exact measure_mono_null (singleton_subset_iff.mpr (show u x ∈ ({u x} : Set ℝ) from rfl)) hzero
  obtain ⟨K,m,d,e⟩ := diffuse_version (μ.map s) (condDistrib id s μ) diffuse
  have joint : (μ.map s) ⊗ₘ K = μ.map (fun x => (s x,x)) := by
    rw [Measure.compProd_congr e,compProd_map_condDistrib ms.aemeasurable measurable_id.aemeasurable]
    rfl
  exact ⟨compressFromCode ms K joint (kernelCode K)⟩

omit [IsProbabilityMeasure μ] in
lemma marginal_ac (ms : Measurable s) (mu : Measurable u)
    (h : μ.map (fun x => (s x,u x)) ≪ (volume : Measure ℝ).prod volume) :
    μ.map s ≪ volume := by
  have z := (h.map measurable_fst).trans Measure.quasiMeasurePreserving_fst.absolutelyContinuous
  rw [Measure.map_map measurable_fst (ms.prodMk mu)] at z
  exact z

end RenewalSymmetry.Marker
