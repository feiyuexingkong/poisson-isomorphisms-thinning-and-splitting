module

public import IndependentPartition

@[expose] public section

/-!
# Independent records over a countable family of disjoint cells
-/
open MeasureTheory Set Function Filter ProbabilityTheory Bornology
open scoped NNReal ENNReal
noncomputable section
namespace UniversalPoisson.Tree
open Codes Config

section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : Ω × ℝ → ℝ} {B : Set ℝ}

def response (F : Ω × ℝ → ℝ) (B : Set ℝ) (x : Ω) : ℝ≥0∞ :=
  unitLaw ((fun u => F (x,u)) ⁻¹' B)

theorem response_meas (mf : Measurable F) (hb : MeasurableSet B) :
    Measurable (response F B) :=
  measurable_measure_prodMk_left (hb.preimage mf)

end

variable {E : Type*} [MetricSpace E] [MeasurableSpace E] {A : Set E}
    {η : Measure E} {r : ℝ≥0} {μ : Measure (Config E)}

def splice (A : Set E) (p : Config E × Config E) : Config E :=
  replaceIn A (cut A p.1,p.2)

omit [MeasurableSpace E] in
theorem splice_inside (A : Set E) (x y : Config E) :
    cut A (splice A (x,y)) = cut A x := agree_replace Subset.rfl x y

omit [MeasurableSpace E] in
theorem splice_outside (A : Set E) (x y : Config E) :
    cut Aᶜ (splice A (x,y)) = cut Aᶜ y := by
  ext z
  simp only [splice,replaceIn,Config.join,cut,mem_inter_iff,mem_union,mem_compl_iff]
  tauto

theorem splice_law (P : Poisson η r μ) (ha : MeasurableSet A) :
    MeasurePreserving (splice A) (μ.prod μ) μ := by
  have := P.prob
  have hp := (measurable_cut ha).prodMap (measurable_id (α := Config E))
  refine ⟨(measurable_replace ha).comp hp,?_⟩
  change (μ.prod μ).map (replaceIn A ∘ Prod.map (cut A) id) = μ
  rw [← Measure.map_map (measurable_replace ha) hp,
    ← Measure.map_prod_map _ μ (measurable_cut ha) measurable_id,Measure.map_id]
  exact P.resample ha

def Inside (A : Set E) (F : Config E × ℝ → ℝ) : Prop :=
  ∀ x y, cut A x = cut A y → ∀ u, F (x,u) = F (y,u)

/-- Replace each test by an integral over an independent outside copy. -/
theorem splice_average (P : Poisson η r μ) (ha : MeasurableSet A)
    {H : Config E → ℝ≥0∞} (mh : Measurable H) :
    (∫⁻ x, H x ∂μ) = ∫⁻ y, ∫⁻ x, H (splice A (x,y)) ∂μ ∂μ := by
  have := P.prob
  have hp := splice_law P ha
  calc
    _ = ∫⁻ x, H x ∂(μ.prod μ).map (splice A) := by rw [hp.map_eq]
    _ = _ := by
      rw [lintegral_map mh hp.measurable]
      exact lintegral_prod_symm' _ (mh.comp hp.measurable)

section
variable {A B : Set E}
omit [MeasurableSpace E] in
theorem subcut_eq {x y : Config E} (h : cut A x = cut A y) (sub : B ⊆ A) :
    cut B x = cut B y :=
  (cut_cut sub x).symm.trans ((congrArg (cut B) h).trans (cut_cut sub y))

omit [MeasurableSpace E] [MetricSpace E] in
theorem outside_of_disjoint (hd : Disjoint A B) : B ⊆ Aᶜ :=
  fun _ hz h => disjoint_left.mp hd h hz

end

namespace Forest
variable {I : Type*}

def seeds (I : Type*) : Measure (I → ℝ) :=
  Measure.infinitePi fun _ => unitLaw

instance (I : Type*) : IsProbabilityMeasure (seeds I) := by
  unfold seeds
  infer_instance

def allRecords (F : I → Config E × ℝ → ℝ)
    (p : Config E × (I → ℝ)) (i : I) : ℝ := F i (p.1,p.2 i)

theorem nodewise [Countable I] [IsProbabilityMeasure μ] {p : I → Config E × ℝ → Prop}
    (h : ∀ i, ∀ᵐ x ∂μ.prod unitLaw, p i x) :
    ∀ᵐ z ∂μ.prod (seeds I), ∀ i, p i (z.1,z.2 i) := by
  apply ae_all_iff.mpr
  intro i
  have hm : MeasurePreserving (fun w : I → ℝ => w i) (seeds I) unitLaw :=
    measurePreserving_eval_infinitePi _ i
  have hpr := (MeasurePreserving.id μ).prod hm
  have hi := h i
  rw [← hpr.map_eq] at hi
  exact ae_of_ae_map hpr.measurable.aemeasurable hi

end Forest
end UniversalPoisson.Tree
