module

public import Campbell

@[expose] public section

/-!
# The insertion identity from void probabilities

Test the two measures on a marked rectangle. On the avoidance
event, only the count outside the excluded set contributes, and that
count is independent of the event. This avoids a choice of ordering
and an argument by conditioning on every finite number of points.
-/
open MeasureTheory Set Function ProbabilityTheory Bornology
open scoped NNReal ENNReal
noncomputable section
namespace UniversalPoisson
open Config
variable {E : Type*} [MetricSpace E] [MeasurableSpace E]
    {η : Measure E} {r : ℝ≥0} {μ : Measure (Config E)} {A B C : Set E}

namespace Config

def addPoint (p : Config E × E) : Config E where
  pts := insert p.2 p.1.pts
  locallyFinite D hd := ((p.1.locallyFinite D hd).insert p.2).subset (by
    rintro _ ⟨rfl|hx,hy⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hx,hy⟩)

omit [MeasurableSpace E] in
theorem add_miss (B : Set E) : addPoint ⁻¹' miss B = miss B ×ˢ Bᶜ := by
  ext p
  simp only [mem_preimage,in_miss,addPoint,mem_prod,mem_compl_iff]
  rw [eq_empty_iff_forall_notMem,eq_empty_iff_forall_notMem]
  simp only [mem_inter_iff,mem_insert_iff]
  grind

theorem add_meas : Measurable (addPoint (E := E)) := by
  apply measurable_generateFrom (s := generators E)
  rintro _ ⟨B,hb,bb,rfl⟩
  rw [add_miss]
  exact (measurable_miss hb bb).prod hb.compl

def mark (p : Config E × E) : Config E × E := (addPoint p,p.2)

theorem mark_meas : Measurable (mark (E := E)) := add_meas.prodMk measurable_snd

theorem pair_ext {ν ξ : Measure (Config E × E)} [IsFiniteMeasure ν]
    (h : ∀ B : Set E, MeasurableSet B → IsBounded B →
      ∀ C : Set E, MeasurableSet C → ν (miss B ×ˢ C) = ξ (miss B ×ˢ C)) :
    ν = ξ := by
  have rect (σ : Measure (Config E × E)) (S : Set (Config E)) (ms : MeasurableSet S)
      (C : Set E) : (σ.restrict (Prod.snd ⁻¹' C)).fst S = σ (S ×ˢ C) := by
    rw [Measure.fst_apply ms,Measure.restrict_apply (measurable_fst ms)]
    rfl
  apply Measure.ext_prod
  intro S C ms mc
  have eq : (ν.restrict (Prod.snd ⁻¹' C)).fst = (ξ.restrict (Prod.snd ⁻¹' C)).fst := by
    apply law_ext
    intro B hb bb
    rw [rect _ _ (measurable_miss hb bb),rect _ _ (measurable_miss hb bb),h _ hb bb _ mc]
  rw [← rect _ _ ms,← rect ξ _ ms,eq]

end Config

namespace Poisson
variable (P : Poisson η r μ)
include P

theorem mean_outside (ma : MeasurableSet A) (ba : IsBounded A)
    (mb : MeasurableSet B) (bb : IsBounded B) (hd : Disjoint A B) :
    (∫⁻ x in miss B, (count A x : ℝ≥0∞) ∂μ) = (r * η A) * μ (miss B) := by
  have hm := measurable_miss mb bb
  have mc := P.mcount _ ma ba
  have indep := (P.indep ma mb hd).comp mc measurable_id
  have e : count A ∘ cut A = count A := funext (cut_count (Subset.refl A))
  rw [e,id_comp] at indep
  have eq : (μ.restrict (miss B)).map (count A) = μ (miss B) • μ.map (count A) := by
    ext S ms
    have h := indep.measure_inter_preimage_eq_mul S (miss B) ms hm
    rw [cut_miss,inter_self] at h
    rw [Measure.map_apply mc ms,Measure.restrict_apply (mc ms),smul_apply,
      Measure.map_apply mc ms,h,smul_eq_mul,mul_comm]
  have mm := measurable_of_countable (fun n : ℕ => (n : ℝ≥0∞))
  rw [← lintegral_map mm mc,eq,lintegral_smul_measure,lintegral_map mm mc,P.mean ma ba,smul_eq_mul,mul_comm (μ (miss B))]

theorem hit_on_miss (ma : MeasurableSet A) (ba : IsBounded A)
    (mb : MeasurableSet B) (bb : IsBounded B) :
    (∫⁻ x in miss B, (count A x : ℝ≥0∞) ∂μ) = (r * η (A ∩ Bᶜ)) * μ (miss B) := by
  rw [← P.mean_outside (ma.inter mb.compl) (ba.subset inter_subset_left) mb bb
    (disjoint_compl_left.mono_left inter_subset_right)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (measurable_miss mb bb)] with x hx
  have he : x.pts ∩ A = x.pts ∩ (A ∩ Bᶜ) := by
    have h := eq_empty_iff_forall_notMem.mp ((in_miss x).mp hx)
    ext y
    simp only [mem_inter_iff,mem_compl_iff]
    exact ⟨fun hy => ⟨hy.1,hy.2,fun h' => h y ⟨hy.1,h'⟩⟩,fun hy => ⟨hy.1,hy.2.1⟩⟩
  simp only [count,he]

variable [StandardBorelSpace E] [SecondCountableTopology E] [OpensMeasurableSpace E] [Nonempty E]

theorem mecke_window (ma : MeasurableSet A) (ba : IsBounded A) :
    campbell μ A = (r : ℝ≥0∞) • (μ.prod (η.restrict A)).map mark := by
  have := P.prob
  have : IsFiniteMeasure (η.restrict A) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (P.finite _ ba).lt_top⟩
  have : IsFiniteMeasure (campbell μ A) := by
    constructor
    rw [← univ_prod_univ,campbell_rect ma ba MeasurableSet.univ MeasurableSet.univ,
      inter_univ,Measure.restrict_univ,P.mean ma ba]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (P.finite _ ba).lt_top
  apply pair_ext
  intro B mb bb C mc
  have hs := (measurable_miss mb bb).prod mc
  have he : mark ⁻¹' (miss B ×ˢ C) = miss B ×ˢ (Bᶜ ∩ C) := by
    change (addPoint ⁻¹' miss B) ∩ (Prod.snd ⁻¹' C) = _
    rw [add_miss]
    ext p
    simp only [mem_inter_iff,mem_preimage,mem_prod,and_assoc]
  rw [campbell_rect ma ba (measurable_miss mb bb) mc,
    P.hit_on_miss (ma.inter mc) (ba.subset inter_subset_left) mb bb,
    smul_apply,smul_eq_mul,Measure.map_apply mark_meas hs,he,
    Measure.prod_prod,Measure.restrict_apply (mb.compl.inter mc),
    show Bᶜ ∩ C ∩ A = A ∩ C ∩ Bᶜ by ac_rfl]
  ac_rfl

end Poisson
end UniversalPoisson
