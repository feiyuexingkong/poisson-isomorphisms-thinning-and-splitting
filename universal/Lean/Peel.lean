module

public import NodeOperations

@[expose] public section

/-!
# Removing one record from a finite collection of tests

Resample the interior from an independent copy. For fixed exterior,
every test unable to see more than the interior count is a function
of a natural number. Only that function needs to be chosen, so there
is no measurable selection in the exterior variable.
-/
open MeasureTheory Set Function Filter ProbabilityTheory Bornology
open scoped NNReal ENNReal
noncomputable section
namespace UniversalPoisson.Tree
open Codes Config

section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N : Ω → ℕ} {F : Ω × ℝ → ℝ} {B : Set ℝ}

def response (F : Ω × ℝ → ℝ) (B : Set ℝ) (x : Ω) : ℝ≥0∞ :=
  unitLaw ((fun u => F (x,u)) ⁻¹' B)

theorem response_meas (mf : Measurable F) (hb : MeasurableSet B) :
    Measurable (response F B) :=
  measurable_measure_prodMk_left (hb.preimage mf)

theorem counted_weight (mn : Measurable N) (mf : Measurable F) (hb : MeasurableSet B)
    (law : (μ.prod unitLaw).map (fun p => (N p.1,F p)) = (μ.map N).prod unitLaw)
    (h : ℕ → ℝ≥0∞) :
    (∫⁻ x, h (N x) * response F B x ∂μ) = (∫⁻ x, h (N x) ∂μ) * unitLaw B := by
  let g : ℕ × ℝ → ℝ≥0∞ := fun z => h z.1 * B.indicator 1 z.2
  have mh : Measurable h := measurable_of_countable _
  have mi : Measurable (B.indicator (1 : ℝ → ℝ≥0∞)) :=
    measurable_const.indicator hb
  have mg : Measurable g := (mh.comp measurable_fst).mul (mi.comp measurable_snd)
  have mp : Measurable (fun p : Ω × ℝ => (N p.1,F p)) :=
    (mn.comp measurable_fst).prodMk mf
  have e := congrArg (fun ρ : Measure (ℕ × ℝ) => ∫⁻ z, g z ∂ρ) law
  rw [lintegral_map mg mp,lintegral_prod (fun p => g (N p.1,F p)) (mg.comp mp).aemeasurable,
    lintegral_prod g mg.aemeasurable,lintegral_map
      (show Measurable (fun n => ∫⁻ u, g (n,u) ∂unitLaw) from
        Measurable.lintegral_prod_right mg) mn] at e
  refine Eq.trans ?_ (e.trans ?_)
  · apply lintegral_congr
    intro x
    have mx : Measurable (fun u => F (x,u)) := mf.comp measurable_prodMk_left
    dsimp only [g,response]
    rw [lintegral_const_mul _ (show Measurable (fun u => B.indicator (1 : ℝ → ℝ≥0∞)
      (F (x,u))) from mi.comp mx),← lintegral_map mi mx,lintegral_indicator_one hb,
      Measure.map_apply mx hb]
  · rw [← lintegral_mul_const _ (show Measurable (fun x => h (N x)) from mh.comp mn)]
    apply lintegral_congr
    intro x
    dsimp only [g]
    rw [lintegral_const_mul _ mi,lintegral_indicator_one hb]

theorem weight_of_fibre (mn : Measurable N) (mf : Measurable F) (hb : MeasurableSet B)
    (law : (μ.prod unitLaw).map (fun p => (N p.1,F p)) = (μ.map N).prod unitLaw)
    (H : Ω → ℝ≥0∞) (hc : ∀ x y, N x = N y → H x = H y) :
    (∫⁻ x, H x * response F B x ∂μ) = (∫⁻ x, H x ∂μ) * unitLaw B := by
  classical
  let h := fun n => if q : ∃ x, N x = n then H q.choose else 0
  have he (x : Ω) : h (N x) = H x := by
    have hq : ∃ y, N y = N x := ⟨x,rfl⟩
    dsimp only [h]
    rw [dite_eq_left hq]
    exact hc _ _ hq.choose_spec
  simpa only [he] using counted_weight mn mf hb law h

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

omit [MeasurableSpace E] in
theorem splice_count (A : Set E) (x y : Config E) :
    count A (splice A (x,y)) = count A x :=
  congrArg (fun u : Config E => u.pts.ncard) (splice_inside A x y)

theorem splice_law (P : Poisson η r μ) (ha : MeasurableSet A) :
    MeasurePreserving (splice A) (μ.prod μ) μ := by
  have := P.prob
  have hp := (measurable_cut ha).prodMap (measurable_id (α := Config E))
  refine ⟨(measurable_replace ha).comp hp,?_⟩
  change (μ.prod μ).map (replaceIn A ∘ Prod.map (cut A) id) = μ
  rw [← Measure.map_map (measurable_replace ha) hp,
    ← Measure.map_prod_map _ μ (measurable_cut ha) measurable_id,Measure.map_id]
  exact P.resample ha

/-- No inspection of the interior beyond its cardinality. -/
def Blind {Z : Type*} (A : Set E) (H : Config E → Z) : Prop :=
  ∀ x y, count A x = count A y → cut Aᶜ x = cut Aᶜ y → H x = H y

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

theorem remove_record (P : Poisson η r μ) (ha : MeasurableSet A) (ba : IsBounded A)
    {F : Config E × ℝ → ℝ} (mf : Measurable F) (loc : Inside A F)
    (law : (μ.prod unitLaw).map (fun p => (count A p.1,F p)) =
      (μ.map (count A)).prod unitLaw)
    {H : Config E → ℝ≥0∞} (mh : Measurable H) (blind : Blind A H)
    {B : Set ℝ} (hb : MeasurableSet B) :
    (∫⁻ x, H x * response F B x ∂μ) = (∫⁻ x, H x ∂μ) * unitLaw B := by
  have := P.prob
  have hm : Measurable (fun x => H x * response F B x) := mh.mul (response_meas mf hb)
  rw [splice_average P ha hm,splice_average P ha mh,
    ← lintegral_mul_const' _ _ (measure_ne_top _ _)]
  apply lintegral_congr
  intro y
  have eq (x : Config E) : response F B (splice A (x,y)) = response F B x := by
    have he : (fun u => F (splice A (x,y),u)) = (fun u => F (x,u)) :=
      funext (loc _ _ (splice_inside A x y))
    exact congrArg (fun z : ℝ → ℝ => unitLaw (z ⁻¹' B)) he
  simp only [eq]
  refine weight_of_fibre (P.mcount A ha ba) mf hb law (fun x => H (splice A (x,y))) ?_
  intro x z hx
  apply blind
  · simpa only [splice_count] using hx
  · rw [splice_outside,splice_outside]

end UniversalPoisson.Tree
