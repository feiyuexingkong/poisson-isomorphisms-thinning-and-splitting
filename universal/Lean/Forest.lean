module

public import Peel

@[expose] public section

/-!
# Joint independence of records on a hierarchy

The only order condition is the one used by the postorder encoder.
When i is below j, j sees the points in i through their count only.
Disjoint nodes need not have the same rank. Neither a root, a bound
on the number of children, nor eventual coalescence is assumed.
-/
open MeasureTheory Set Function Filter ProbabilityTheory Bornology
open scoped NNReal ENNReal
noncomputable section
namespace UniversalPoisson.Tree
open Codes Config

variable {I E : Type*} [MetricSpace E] [MeasurableSpace E] {η : Measure E}
  {r : ℝ≥0} {μ : Measure (Config E)} {A : I → Set E}
  {F : I → Config E × ℝ → ℝ} {level : I → ℕ}

structure Forest (μ : Measure (Config E)) (A : I → Set E) (level : I → ℕ)
    (F : I → Config E × ℝ → ℝ) : Prop where
  sets : ∀ i, MeasurableSet (A i)
  bdd : ∀ i, IsBounded (A i)
  meas : ∀ i, Measurable (F i)
  inside : ∀ i, Inside (A i) (F i)
  fresh : ∀ i, (μ.prod unitLaw).map (fun p => (count (A i) p.1,F i p)) =
    (μ.map (count (A i))).prod unitLaw
  order : ∀ i j, j ≠ i → level i ≤ level j → ∀ u,
    Blind (A i) (fun x => F j (x,u))

namespace Forest

theorem peel_product (a : Forest μ A level F) (P : Poisson η r μ)
    {H : Config E → ℝ≥0∞} (mh : Measurable H) (s : Finset I)
    (blind : ∀ i ∈ s, Blind (A i) H) (B : I → Set ℝ) (mb : ∀ i ∈ s, MeasurableSet (B i)) :
    (∫⁻ x, H x * ∏ i ∈ s, response (F i) (B i) x ∂μ) =
      (∫⁻ x, H x ∂μ) * ∏ i ∈ s, unitLaw (B i) := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨i,hi,least⟩ := Finset.exists_min_image s level hs
      let Z := fun x => H x * ∏ j ∈ s.erase i, response (F j) (B j) x
      have inc := Finset.erase_subset i s
      have mz : Measurable Z := mh.mul (Finset.measurable_prod _ fun j hj =>
        response_meas (a.meas j) (mb j (inc hj)))
      have bz : Blind (A i) Z := by
        intro x y h1 h2
        unfold Z
        rw [blind i hi x y h1 h2]
        congr 1
        apply Finset.prod_congr rfl
        intro j hj
        have ord := a.order i j (Finset.mem_erase.mp hj).1 (least j (inc hj))
        have he : (fun u => F j (x,u)) = (fun u => F j (y,u)) :=
          funext fun u => ord u x y h1 h2
        exact congrArg (fun f : ℝ → ℝ => unitLaw (f ⁻¹' B j)) he
      have red := remove_record P (a.sets i) (a.bdd i) (a.meas i) (a.inside i)
        (a.fresh i) mz bz (mb i hi)
      have prev : (∫⁻ x, Z x ∂μ) = (∫⁻ x, H x ∂μ) * ∏ j ∈ s.erase i, unitLaw (B j) :=
        ih (s.erase i) (Finset.erase_ssubset hi) (fun j hj => blind j (inc hj))
          (fun j hj => mb j (inc hj))
      rw [prev,mul_assoc,Finset.prod_erase_mul _ _ hi] at red
      refine Eq.trans ?_ red
      apply lintegral_congr
      intro x
      unfold Z
      rw [mul_assoc,Finset.prod_erase_mul _ _ hi]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
      simp

def seeds (I : Type*) : Measure (I → ℝ) :=
  Measure.infinitePi fun _ => unitLaw

instance (I : Type*) : IsProbabilityMeasure (seeds I) := by
  unfold seeds
  infer_instance

def allRecords (F : I → Config E × ℝ → ℝ)
    (p : Config E × (I → ℝ)) (i : I) : ℝ := F i (p.1,p.2 i)

theorem allRecords_meas (a : Forest μ A level F) : Measurable (allRecords F) :=
  Measurable.of_eval fun i =>
    (a.meas i).comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))

theorem cylinder (a : Forest μ A level F) (P : Poisson η r μ)
    {C : Set (Config E)} (hc : MeasurableSet C)
    (s : Finset I) (hh : ∀ i ∈ s, Blind (A i) (C.indicator (1 : Config E → ℝ≥0∞)))
    (B : I → Set ℝ) (mb : ∀ i ∈ s, MeasurableSet (B i)) :
    (μ.prod (seeds I)) ((C ×ˢ Set.univ) ∩ allRecords F ⁻¹' Set.pi (s : Set I) B) =
      μ C * ∏ i ∈ s, unitLaw (B i) := by
  have mp := MeasurableSet.pi s.countable_toSet mb
  have he := a.peel_product P (H := C.indicator 1) (measurable_const.indicator hc) s hh B mb
  rw [lintegral_indicator_one hc] at he
  rw [Measure.prod_apply ((hc.prod MeasurableSet.univ).inter (mp.preimage a.allRecords_meas))]
  refine Eq.trans ?_ he
  apply lintegral_congr
  intro x
  let D := fun i => (fun u => F i (x,u)) ⁻¹' B i
  have md : ∀ i ∈ s, MeasurableSet (D i) := fun i hi =>
    (mb i hi).preimage ((a.meas i).comp measurable_prodMk_left)
  by_cases hx : x ∈ C
  · rw [indicator_of_mem hx,Pi.one_apply,one_mul]
    have eq : Prod.mk x ⁻¹' ((C ×ˢ (univ : Set (I → ℝ))) ∩
        allRecords F ⁻¹' Set.pi (s : Set I) B) = Set.pi (s : Set I) D := by
      ext w
      simp [allRecords,hx,D,Set.mem_pi]
    rw [eq]
    exact Measure.infinitePi_pi _ md
  · have eq : Prod.mk x ⁻¹' ((C ×ˢ (univ : Set (I → ℝ))) ∩
        allRecords F ⁻¹' Set.pi (s : Set I) B) = ∅ := by
      ext w
      simp [hx]
    rw [eq,measure_empty,indicator_of_notMem hx,zero_mul]

/-- Full independence for arbitrary index sets, with no assumption that
different branches of the hierarchy ever have a common ancestor. -/
theorem iid (a : Forest μ A level F) (P : Poisson η r μ) :
    (μ.prod (seeds I)).map (allRecords F) = seeds I := by
  have := P.prob
  apply Measure.eq_infinitePi
  intro s B mb
  have h : ∀ i ∈ s, Blind (A i) ((univ : Set (Config E)).indicator (1 : Config E → ℝ≥0∞)) :=
    fun _ _ _ _ _ _ => by simp
  rw [Measure.map_apply a.allRecords_meas (MeasurableSet.pi s.countable_toSet mb)]
  simpa only [univ_prod_univ,univ_inter,measure_univ,one_mul] using
    a.cylinder P MeasurableSet.univ s h B mb

theorem scaled_product {ρ : Measure (I → ℝ)} {c : ℝ≥0∞} (hc : c ≠ ∞)
    (h : ∀ s : Finset I, ∀ B : I → Set ℝ, (∀ i ∈ s, MeasurableSet (B i)) →
      ρ (Set.pi (s : Set I) B) = c * ∏ i ∈ s, unitLaw (B i)) :
    ρ = c • seeds I := by
  by_cases hz : c = 0
  · have hu : ρ univ = 0 := by
      simpa [hz] using h ∅ (fun _ => univ) (fun _ _ => MeasurableSet.univ)
    rw [hz,zero_smul]
    ext S _
    exact measure_mono_null (subset_univ S) hu
  have he : c⁻¹ • ρ = seeds I := by
    apply Measure.eq_infinitePi
    intro s B mb
    rw [smul_apply,smul_eq_mul,h s B mb,← mul_assoc,ENNReal.inv_mul_cancel hz hc,one_mul]
  rw [← he,smul_smul,ENNReal.mul_inv_cancel hz hc,one_smul]

theorem independent (a : Forest μ A level F) (P : Poisson η r μ)
    {Z : Type*} [MeasurableSpace Z] {D : Config E → Z}
    (md : Measurable D) (blind : ∀ i, Blind (A i) D) :
    (μ.prod (seeds I)).map (fun p => (D p.1,allRecords F p)) =
      (μ.map D).prod (seeds I) := by
  have := P.prob
  have : IsProbabilityMeasure (μ.map D) := by
    constructor
    rw [Measure.map_apply md MeasurableSet.univ,preimage_univ,measure_univ]
  have ma := a.allRecords_meas
  have m : Measurable (fun p => (D p.1,allRecords F p)) := (md.comp measurable_fst).prodMk ma
  symm
  apply Measure.prod_eq
  intro C S hc hs
  let U := D ⁻¹' C
  let V := U ×ˢ (univ : Set (I → ℝ))
  have hu : MeasurableSet U := hc.preimage md
  let ρ := ((μ.prod (seeds I)).restrict V).map (allRecords F)
  have hρ (B : Set (I → ℝ)) (hb : MeasurableSet B) :
      ρ B = (μ.prod (seeds I)) (V ∩ allRecords F ⁻¹' B) := by
    unfold ρ
    rw [Measure.map_apply ma hb,
      Measure.restrict_apply (hb.preimage ma),inter_comm]
  have h : ρ = μ U • seeds I := by
    apply scaled_product (measure_ne_top _ _)
    intro s B mb
    rw [hρ _ (MeasurableSet.pi s.countable_toSet mb)]
    apply a.cylinder P hu s _ B mb
    intro i _ x y he hc'
    have ed := blind i x y he hc'
    have same : x ∈ U ↔ y ∈ U := by
      change D x ∈ C ↔ D y ∈ C
      rw [ed]
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx,indicator_of_mem (same.mp hx)]
      rfl
    · rw [indicator_of_notMem hx,indicator_of_notMem (mt same.mpr hx)]
  have eq : (fun p => (D p.1,allRecords F p)) ⁻¹' (C ×ˢ S) = V ∩ allRecords F ⁻¹' S := by
    ext p
    simp [V,U]
  rw [Measure.map_apply m (hc.prod hs),eq,← hρ S hs,h,smul_apply,smul_eq_mul,
    Measure.map_apply md hc]

end Forest
end UniversalPoisson.Tree
