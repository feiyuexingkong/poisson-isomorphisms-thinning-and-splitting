module

public import CountWindows

@[expose] public section

/-!
# A finite-motion obstruction

A diffuse Poisson process almost surely has no distinct pair of points
x and g x. The event that every point is fixed therefore agrees almost
surely with the event that the configuration is fixed. For a finite
positive motion set its probability decreases strictly in the rate.
-/

open MeasureTheory MeasurableSpace Set Filter Function TopologicalSpace IIDCloud
open FinitePoissonSplitting
open scoped ENNReal Topology

noncomputable section
namespace PoissonGroups

variable {S : Type*} [MeasurableSpace S] {g : S → S}

def NoPairs (g : S → S) (c : Cloud S) : Prop :=
  ∀ z ∈ c.pts, g z ∈ c.pts → g z = z

omit [MeasurableSpace S] in
lemma pairs_on_sample {n : ℕ} {x : Fin n → S} (hx : Injective x) :
    NoPairs g (sample x) ↔ ∀ i j, g (x i) ≠ x j ∨ i = j := by
  constructor
  · intro h i j
    by_cases he : g (x i) = x j
    · exact Or.inr (hx ((h _ ((mem_sample hx).mpr ⟨i,rfl⟩)
        ((mem_sample hx).mpr ⟨j,he.symm⟩)).symm.trans he))
    exact Or.inl he
  · intro h z hz hg
    obtain ⟨i,rfl⟩ := (mem_sample hx).mp hz
    obtain ⟨j,he⟩ := (mem_sample hx).mp hg
    exact he.symm.trans (congrArg x ((h i j).resolve_left (not_not.mpr he.symm)).symm)

lemma pairs_meas [StandardBorelSpace S] (hg : Measurable g) :
    MeasurableSet {c | NoPairs g c} := by
  classical
  apply IIDCloud.measurableSet_iff.mpr
  intro n
  have e : sample ⁻¹' {c | NoPairs g c} =
      {x : Fin n → S | Injective x}ᶜ ∪
        ⋂ (i : Fin n) (j : Fin n), {x | g (x i) ≠ x j ∨ i = j} := by
    ext x
    by_cases hx : Injective x
    · simp only [mem_preimage,mem_ofPred_eq,pairs_on_sample hx,mem_union,mem_compl_iff,hx,
        not_true_eq_false,false_or,mem_iInter]
    simp [sample,hx,NoPairs]
  rw [e]
  apply measurable_injective.compl.union
  apply MeasurableSet.iInter
  intro i
  apply MeasurableSet.iInter
  intro j
  by_cases h : i = j
  · simp [h]
  simp only [h,or_false,ne_eq]
  exact (measurableSet_eq_fun (hg.comp (measurable_pi_apply i)) (measurable_pi_apply j)).compl

lemma process_pairs [StandardBorelSpace S] (hg : Measurable g) (ν : Measure S)
    [IsProbabilityMeasure ν] [NullSingletonClass ν] (a : ℝ) :
    ∀ᵐ c ∂process ν a, NoPairs g c := by
  have ne : ∀ᵐ p ∂ν.prod ν, g p.1 ≠ p.2 := by
    apply (Measure.ae_prod_iff_ae_ae
      (measurableSet_eq_fun (hg.comp measurable_fst) measurable_snd).compl).mpr
    filter_upwards with x
    simp [ae_iff]
  unfold process
  apply Measure.ae_sum_iff.mpr
  intro n
  apply Measure.ae_smul_measure
  apply (ae_map_iff measurable_sample.aemeasurable (pairs_meas hg)).mpr
  have ev : ∀ᵐ x ∂iid ν n, ∀ i j, g (x i) ≠ x j ∨ i = j := by
    apply ae_all_iff.mpr
    intro i
    apply ae_all_iff.mpr
    intro j
    by_cases hij : i = j
    · exact ae_of_all _ fun _ => Or.inr hij
    filter_upwards [(mp_pair ν hij).quasiMeasurePreserving.ae ne] with _ hx using Or.inl hx
  filter_upwards [ae_injective ν n,ev] with x hx he using (pairs_on_sample hx).mpr he

namespace Config

variable [TopologicalSpace S] [T2Space S] [BorelSpace S] [SigmaCompactSpace S]
  {η : Measure S} {μ : Measure (Config S)} {a : ℝ}

lemma miss_all {U : Set S} (hu : MeasurableSet U) : MeasurableSet (miss U) := by
  have e : miss U = ⋂ n, miss (U ∩ compactCovering S n) := by
    ext X
    rw [mem_iInter]
    constructor
    · exact fun h n z hz hu' => h z hz hu'.1
    · intro h z hz hu'
      obtain ⟨n,hn⟩ := exists_mem_compactCovering z
      exact h n z hz ⟨hu',hn⟩
  rw [e]
  exact MeasurableSet.iInter fun n => miss_meas
    (hu.inter (isCompact_compactCovering S n).measurableSet)
    ⟨_,isCompact_compactCovering S n,inter_subset_right⟩

lemma Poisson.void_finite (hm : Poisson η a μ) {U : Set S} (hu : MeasurableSet U)
    (hf : η U ≠ ∞) : μ (miss U) = ENNReal.ofReal (Real.exp (-a * η.real U)) := by
  have := hm.probability
  let V (n : ℕ) := U ∩ compactCovering S n
  have me (n) : MeasurableSet (V n) := hu.inter (isCompact_compactCovering S n).measurableSet
  have bd (n) : bounded (V n) := ⟨_,isCompact_compactCovering S n,inter_subset_right⟩
  have mono : Monotone V := fun _ _ hij _ hz => ⟨hz.1,compactCovering_subset S hij hz.2⟩
  have anti : Antitone (miss ∘ V) := fun _ _ hij _ hx z hz hv => hx z hz (mono hij hv)
  have eq : ⋃ n, V n = U := by
    rw [show V = (fun n => U ∩ compactCovering S n) by rfl,← inter_iUnion,
      iUnion_compactCovering,inter_univ]
  have he : ⋂ n, miss (V n) = miss U := by
    ext X
    rw [← eq]
    simp only [mem_iInter,miss,mem_ofPred_eq,mem_iUnion]
    grind
  have l := tendsto_measure_iInter_atTop (μ := μ)
    (fun n => (miss_meas (me n) (bd n)).nullMeasurableSet) anti ⟨0,measure_ne_top _ _⟩
  rw [he] at l
  have r := tendsto_measure_iUnion_atTop (μ := η) mono
  rw [eq] at r
  have e := ENNReal.tendsto_ofReal
    (Real.continuous_exp.continuousAt.tendsto.comp
      (tendsto_const_nhds (x := -a) |>.mul ((ENNReal.tendsto_toReal hf).comp r)))
  refine tendsto_nhds_unique l (e.congr ?_)
  exact fun n => (hm.void (V n) (me n) (bd n)).symm

variable [SecondCountableTopology S] [StandardBorelSpace S]
  [IsFiniteMeasureOnCompacts η] [NullSingletonClass η]

lemma Poisson.no_pairs (hm : Poisson η a μ) (ha : 0 ≤ a) (hg : Measurable g) :
    ∀ᵐ X ∂μ, ∀ z ∈ X.pts, g z ∈ X.pts → g z = z := by
  have := hm.probability
  have h (n : ℕ) : ∀ᵐ X ∂μ, ∀ z ∈ X.pts ∩ compactCovering S n,
      g z ∈ X.pts ∩ compactCovering S n → g z = z := by
    let K := compactCovering S n
    have hc : IsCompact K := isCompact_compactCovering S n
    have mk := hc.measurableSet
    have bk : bounded K := ⟨K,hc,Subset.rfl⟩
    have hf : η K ≠ ∞ := hc.measure_lt_top.ne
    by_cases hp : η K = 0
    · have ev : ∀ᵐ X ∂μ, X ∈ miss K := by
        apply ae_iff.mpr
        apply (prob_compl_eq_zero_iff (miss_meas mk bk)).mpr
        rw [hm.void K mk bk]
        simp [measureReal_def,hp]
      filter_upwards [ev] with X hx
      exact fun z hz _ => (hx z hz.1 hz.2).elim
    have := inside_probability hp hf
    have ev : ∀ᵐ c ∂μ.map (cut bk), NoPairs g c := by
      rw [hm.restriction ha mk bk hp hf]
      exact process_pairs hg _ _
    filter_upwards [ae_of_ae_map (measurable_cut mk bk).aemeasurable ev] with X hx
    exact fun z hz hz' => hx z ((mem_cut bk X z).mpr hz) ((mem_cut bk X _).mpr hz')
  filter_upwards [ae_all_iff.mpr h] with X hx
  intro z hz hz'
  obtain ⟨i,hi⟩ := exists_mem_compactCovering z
  obtain ⟨j,hj⟩ := exists_mem_compactCovering (g z)
  exact hx (max i j) z ⟨hz,compactCovering_subset S (le_max_left _ _) hi⟩
    ⟨hz',compactCovering_subset S (le_max_right _ _) hj⟩

def motion (g : S → S) := {z | g z ≠ z}

/-- Equivariance for each fixed transformation, formulated directly on
point sets. Only configurations with locally finite images are tested. -/
def Commutes (g : S → S) (F : Config S → Config S) (μ : Measure (Config S)) :=
  ∀ᵐ X ∂μ, ∀ Y : Config S, Y.pts = g '' X.pts → (F Y).pts = g '' (F X).pts

lemma fixed_void (hm : Poisson η a μ) (ha : 0 ≤ a) (hg : Measurable g)
    (hf : η (motion g) ≠ ∞) :
    μ {X : Config S | X.pts = g '' X.pts} = ENNReal.ofReal (Real.exp (-a * η.real (motion g))) := by
  have me : MeasurableSet (motion g) := (measurableSet_eq_fun hg measurable_id).compl
  refine Eq.trans (measure_congr ?_) (hm.void_finite me hf)
  filter_upwards [hm.no_pairs ha hg] with X hx
  constructor
  · intro h z hz hne
    change X.pts = g '' X.pts at h
    exact hne (hx z hz (h.symm ▸ (show g z ∈ g '' X.pts from ⟨z,hz,rfl⟩)))
  · intro h
    have all (z) (hz : z ∈ X.pts) : g z = z := not_not.mp (h z hz)
    exact (Set.image_congr all).trans (Set.image_id X.pts) |>.symm

theorem factor_rate_le {ν : Measure (Config S)} {b : ℝ}
    (hm : Poisson η a μ) (hn : Poisson η b ν) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hg : Measurable g) (hw : 0 < η.real (motion g)) (hf : η (motion g) ≠ ∞)
    {F : Config S → Config S} (mp : MeasurePreserving F μ ν) (comm : Commutes g F μ) :
    b ≤ a := by
  have me : MeasurableSet (motion g) := (measurableSet_eq_fun hg measurable_id).compl
  have sub : {X : Config S | X.pts = g '' X.pts} ≤ᵐ[μ] F ⁻¹' miss (motion g) := by
    filter_upwards [comm,mp.quasiMeasurePreserving.ae (hn.no_pairs hb hg)] with X hx no
    intro h z hz hne
    have he := hx X h
    have : g z ∈ (F X).pts := by
      rw [he]
      exact ⟨z,hz,rfl⟩
    exact hne (no z hz this)
  have le := measure_mono_ae sub
  rw [fixed_void hm ha hg hf,← Measure.map_apply mp.measurable (miss_all me),
    mp.map_eq,hn.void_finite me hf] at le
  have le' := (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp le
  exact neg_le_neg_iff.mp ((mul_le_mul_iff_left₀ hw).mp (Real.exp_le_exp.mp le'))

/-- Distinct rates cannot be isomorphic. Even a pair of equivariant
factors in opposite directions forces equality. -/
theorem finite_motion {ν : Measure (Config S)} {b : ℝ}
    (hm : Poisson η a μ) (hn : Poisson η b ν) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hg : Measurable g) (hw : 0 < η (motion g)) (hf : η (motion g) ≠ ∞)
    {F H : Config S → Config S} (mp : MeasurePreserving F μ ν) (comm : Commutes g F μ)
    (mp' : MeasurePreserving H ν μ) (comm' : Commutes g H ν) :
    a = b := by
  have hp : 0 < η.real (motion g) := ENNReal.toReal_pos hw.ne' hf
  exact le_antisymm (factor_rate_le hn hm hb ha hg hp hf mp' comm')
    (factor_rate_le hm hn ha hb hg hp hf mp comm)

end Config
end PoissonGroups
