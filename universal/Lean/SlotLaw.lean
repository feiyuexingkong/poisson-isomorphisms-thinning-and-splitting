module

public import PointSlots

@[expose] public section

/-!
# Conditional distribution and simultaneous recovery of all occupants
-/
open MeasureTheory Set Function ProbabilityTheory Bornology Metric
open scoped NNReal ENNReal
noncomputable section
namespace UniversalPoisson.Sites.Slots
open Codes Config UniversalPoisson.Tree

variable {E H T I : Type*} [MetricSpace E] [MeasurableSpace E]
  [MeasurableSpace H] [MeasurableSpace T] {η : Measure E} (s : Slots η I H T)
  [SecondCountableTopology E] [OpensMeasurableSpace E] [StandardBorelSpace E]
  [Nonempty E] [SFinite η] [NullSingletonClass η]
  {r : ℝ≥0} {μ : Measure (Config E)} (P : Poisson η r μ)
  (g : ∀ᵐ x ∂μ, x ∈ s.good)

include P g

theorem back (i : I) :
    ∀ᵐ x ∂μ, s.codec.sample (s.label x i) (s.marks x i) = s.point i x := by
  let D := {x | s.codec.sample (s.label x i) (s.marks x i) ≠ s.point i x}
  have md : MeasurableSet D := (measurableSet_eq_fun
    (s.codec.ms.comp (((s.key_meas i).comp s.data_meas).prodMk
      ((measurable_pi_apply i).comp s.marks_meas))) (s.point_meas i)).compl
  rw [ae_iff]
  have eq : D =ᵐ[μ] s.good ∩ D := by
    filter_upwards [g] with x hx
    simp [hx]
  change μ D = 0
  rw [measure_congr eq]
  have law (x : Config E) (hx : x ∈ s.good) :
      normalized η (inner (s.place i x)) (Config.move x (s.point i x) ⁻¹' D) = 0 := by
    have hv : ∀ᵐ w ∂normalized η (inner (s.place i x)),
        s.codec.sample (s.label x i) (s.codec.encode (s.label x i) w) = w :=
      s.codec.value _
    apply (ae_iff (p := fun w =>
      let y := Config.move x (s.point i x) w
      s.codec.sample (s.label y i) (s.marks y i) = s.point i y)).mp
    filter_upwards [normalized_mem (s.place i x),hv] with w hw he
    obtain ⟨_,eq',hz,_⟩ := s.stable x hx i w hw
    simp only [marks,label,eq',hz]
    exact he
  rw [s.test P i s.good_meas md (Subset.refl _)
    (fun x hx w hw => (s.stable x hx i w hw).1) ENNReal.zero_ne_top law,mul_zero]

theorem cylinder {C : Set H} (mc : MeasurableSet C) (J : Finset I) (B : I → Set ℝ)
    (mb : ∀ i ∈ J, MeasurableSet (B i)) :
    μ (s.publicData ⁻¹' C ∩ s.marks ⁻¹' Set.pi (J : Set I) B) =
      μ (s.publicData ⁻¹' C) * ∏ i ∈ J, unitLaw (B i) := by
  classical
  let U (K : Finset I) := s.good ∩ (s.publicData ⁻¹' C ∩ s.marks ⁻¹' Set.pi (K : Set I) B)
  have drop (K : Finset I) :
      μ (s.publicData ⁻¹' C ∩ s.marks ⁻¹' Set.pi (K : Set I) B) = μ (U K) := by
    apply measure_congr
    filter_upwards [g] with x hx
    simp only [U,mem_inter_iff,hx,true_and]
  induction J using Finset.induction_on with
  | empty => simp [Set.pi]
  | @insert i J hi ih =>
    have m (j : I) (hj : j ∈ J) := mb j (Finset.mem_insert_of_mem hj)
    have mu : MeasurableSet (U J) := s.good_meas.inter ((s.data_meas mc).inter
      (s.marks_meas (MeasurableSet.pi J.countable_toSet m)))
    have inv : ∀ x ∈ U J, ∀ w ∈ inner (s.place i x),
        Config.move x (s.point i x) w ∈ U J := by
      rintro x ⟨hx,hc,hb⟩ w hw
      obtain ⟨hg,he,_,ho⟩ := s.stable x hx i w hw
      refine ⟨hg,?_,?_⟩
      · rw [mem_preimage,he]
        exact hc
      intro j hj
      have ne : j ≠ i := by rintro rfl; exact hi hj
      change s.marks _ j ∈ B j
      simp only [marks,label,he,ho j ne]
      exact hb j hj
    have eq : U (insert i J) = U J ∩ (fun x => s.marks x i) ⁻¹' B i := by
      ext x
      simp only [U,mem_inter_iff,mem_preimage,Set.mem_pi,Finset.mem_coe,
        Finset.mem_insert,forall_eq_or_imp]
      tauto
    have e := (drop J).symm.trans (ih m)
    rw [drop,eq,s.one_mark P i mu inter_subset_left inv (mb _ (Finset.mem_insert_self _ _)),
      e,Finset.prod_insert hi]
    ac_rfl


theorem independent :
    μ.map (fun x => (s.publicData x,s.marks x)) =
      (μ.map s.publicData).prod (Forest.seeds I) := by
  have := P.prob
  have : IsProbabilityMeasure (μ.map s.publicData) := by
    constructor
    rw [Measure.map_apply s.data_meas MeasurableSet.univ,preimage_univ,measure_univ]
  symm
  apply Measure.prod_eq
  intro C S hc hs
  let U := s.publicData ⁻¹' C
  have m : MeasurableSet U := s.data_meas hc
  let ρ := (μ.restrict U).map s.marks
  have hρ (B : Set (I → ℝ)) (hb : MeasurableSet B) :
      ρ B = μ (U ∩ s.marks ⁻¹' B) := by
    rw [show ρ = (μ.restrict U).map s.marks from rfl,Measure.map_apply s.marks_meas hb,
      Measure.restrict_apply (hb.preimage s.marks_meas),inter_comm]
  have h : ρ = μ U • Forest.seeds I := by
    apply Forest.scaled_product (measure_ne_top _ _)
    intro J B mb
    rw [hρ _ (MeasurableSet.pi J.countable_toSet mb)]
    exact s.cylinder P g hc J B mb
  rw [Measure.map_apply (s.data_meas.prodMk s.marks_meas) (hc.prod hs),
    Measure.map_apply s.data_meas hc]
  change μ (U ∩ s.marks ⁻¹' S) = μ U * Forest.seeds I S
  rw [← hρ _ hs,h,smul_apply,smul_eq_mul]

theorem slot_iso [Countable I] [StandardBorelSpace H] :
    IsoAt μ ((μ.map s.publicData).prod (Forest.seeds I))
      (fun x => (s.publicData x,s.marks x)) := by
  have := P.prob
  have mf := s.data_meas.prodMk s.marks_meas
  refine ⟨⟨mf,s.independent P g⟩,
    decode_when_inj mf (g.and (ae_all_iff.mpr (s.back P g))) ?_⟩
  intro x hx y hy he
  have ha : s.publicData x = s.publicData y := congrArg Prod.fst he
  have hb : s.marks x = s.marks y := congrArg Prod.snd he
  apply s.identify _ hx.1 _ hy.1 ha
  intro i
  rw [← hx.2 i,← hy.2 i,hb,label,label,ha]

end UniversalPoisson.Sites.Slots
