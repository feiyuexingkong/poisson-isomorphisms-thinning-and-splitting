module

public import CodingTail

@[expose] public section

/-!
# No marked marginal of a binary partition has a bounded window
-/

open MeasureTheory MeasurableSpace Set Filter Function TopologicalSpace IIDCloud
open UniversalPoisson.Codes FinitePoissonSplitting
open scoped ENNReal Pointwise

noncomputable section
namespace PoissonGroups

open Marked
namespace Tower

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] (U : Tower G) (η : Measure G)
    {a b : ℝ} {μ : Measure (Config G)}

variable [BorelSpace G] [T2Space G] [SecondCountableTopology G] [WeaklyLocallyCompactSpace G]
    [η.IsHaarMeasure]

include U in
/-- This excludes even a predictor that agrees only almost surely,
for one fixed compact target with nonempty interior. -/
theorem no_local_mark (hnd : ¬ DiscreteTopology G) (ha : 0 < a) (hb : 0 < b)
    (hm : Config.Poisson η (a+b) μ) {A B : Marking G} (q : Competitor η a b μ A B)
    {K D : Set G} (hK : IsCompact K) (hD : IsCompact D) (hd : (interior D).Nonempty)
    {f : Cloud G → Cloud (G × ℝ)} (mf : Measurable f) :
    ¬ ∀ᵐ X ∂μ, f (Config.cut (bound hK) X) = look (bound hD) A X := by
  intro localize
  have := hm.probability
  have := group_standard G
  obtain ⟨n,hn⟩ := (hK.union hD).elim_directed_cover
    (fun k => ((U.chain k).H : Set G)) (fun k => (U.chain k).op)
    (by rw [U.cover]; exact subset_univ _) U.mono.directed_le
  let C := U.chain n
  have kC : K ⊆ C.H := subset_union_left.trans hn
  have dC : D ⊆ C.H := subset_union_right.trans hn
  have pos : η C.H ≠ 0 := (C.pos η).ne'
  have fin := (C.cp.measure_lt_top (μ:=η)).ne
  let P : Cloud G → Cloud (G × ℝ) := f ∘ Config.cut (bound hK) ∘ finiteConfig
  have mp : Measurable P :=
    mf.comp ((Config.measurable_cut hK.measurableSet _).comp finiteConfig_meas)
  have hits : ∀ᵐ X ∂μ, X ∈ blank (look (bound C.cp) B) → X ∈ Config.miss D := by
    filter_upwards [localize,q.forced hnd ha C.cp hD dC pos mp] with X hx he hv
    by_contra bad
    have eq : Config.cut (bound hK) (finiteConfig (Config.cut (bound C.cp) X)) =
        Config.cut (bound hK) X := by
      ext x
      simp only [Config.mem_cut]
      change (x ∈ (Config.cut _ X).pts ∧ _) ↔ _
      rw [Config.mem_cut]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,kC h.2⟩,h.2⟩⟩
    exact he ⟨hv,bad⟩ (by simpa only [P,comp_apply,eq] using hx)
  let V (g : C.H) := (g.val * ·) ⁻¹' interior D
  have op (g) : IsOpen (V g) := isOpen_interior.preimage (continuous_const.mul continuous_id)
  have cv : (C.H : Set G) ⊆ ⋃ g, V g := by
    obtain ⟨z,hz⟩ := hd
    intro y hy
    have hzy := C.H.mul_mem (dC (interior_subset hz)) (C.H.inv_mem hy)
    exact mem_iUnion.mpr ⟨⟨z*y⁻¹,hzy⟩,show z*y⁻¹*y ∈ interior D by rwa [inv_mul_cancel_right]⟩
  obtain ⟨T,hT⟩ := C.cp.elim_finite_subcover V op cv
  have each (g : C.H) : ∀ᵐ X ∂μ, X ∈ blank (look (bound C.cp) B) → X ∈ Config.miss (V g) := by
    have mt : MeasurePreserving (Config.translate g.val) μ μ := by
      rw [Config.translate_eq]
      exact hm.mp (e := Homeomorph.mulLeft g.val) (measurePreserving_mul_left η g.val)
    filter_upwards [mt.quasiMeasurePreserving.ae hits,q.symB g.val] with X hx hs hv
    have blank_t : Config.translate g.val X ∈ blank (look (bound C.cp) B) := by
      have em := (cut_miss (bound_band (bound C.cp)) (B X)).mp hv
      apply (cut_miss (bound_band (bound C.cp)) _).mpr
      rw [Config.miss]
      simp only [mem_ofPred_eq,hs,forall_mem_image]
      rintro ⟨y,u⟩ hq ⟨hy,hu⟩
      change g.val * y ∈ C.H at hy
      exact em (y,u) hq ⟨by simpa using C.H.mul_mem (C.H.inv_mem g.property) hy,hu⟩
    intro y hy hy'
    exact hx blank_t (g.val*y) (by rw [Config.translate_eq]; exact ⟨y,hy,rfl⟩)
      (interior_subset hy')
  have le : μ.real (blank (look (bound C.cp) B)) ≤ μ.real (Config.miss C.H) := by
    apply real_mono
    have joint : ∀ᵐ X ∂μ, ∀ g ∈ T, X ∈ blank (look (bound C.cp) B) → X ∈ Config.miss (V g) :=
      (eventually_all_finite T.finite_toSet).mpr (fun g _ => each g)
    filter_upwards [joint] with X hx hv y hy hy'
    obtain ⟨g,hg,hg'⟩ := mem_iUnion₂.mp (hT hy')
    exact hx g hg hv y hy hg'
  have := Config.inside_probability pos fin
  rw [blank_prob (look_mp C.cp.measurableSet (bound C.cp) pos fin q.mb q.second hb),
    show μ.real (Config.miss C.H) = _ from measureReal_def (μ:=μ) (s:=Config.miss C.H),
    hm.void _ C.cp.measurableSet (bound C.cp),
    ENNReal.toReal_ofReal (Real.exp_pos _).le,Real.exp_le_exp] at le
  nlinarith [C.volume_pos η]

end Tower
end PoissonGroups
