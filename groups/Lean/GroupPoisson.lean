module

public import GroupConfigurations

@[expose] public section

/-!
# Independent coset laws from void probabilities

A finite family of different cosets can be tested by one relatively
compact avoidance event. Its probability factors. Avoidance events
generate the counting sigma-field, so this identifies the full joint
input law, including all point positions, on any such family.
-/

open MeasureTheory MeasurableSpace Set Filter Function TopologicalSpace IIDCloud
open FinitePoissonSplitting
open scoped ENNReal Pointwise

noncomputable section
namespace PoissonGroups
namespace Block

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] (B : Block G)
  {n : ℕ} {r : Fin n → G} {U : Fin n → Set B.H}

def regions (r : Fin n → G) (U : Fin n → Set B.H) :=
  ⋃ i, B.atPoint (r i) '' U i

def vector (r : Fin n → G) (X : Config G) : Fin n → Cloud B.H :=
  fun i => B.read (r i) X

omit [MeasurableSpace G] [BorelSpace G] in
lemma vector_void (r : Fin n → G) (U : Fin n → Set B.H) :
    B.vector r ⁻¹' univ.pi (fun i => avoid (U i)) = Config.miss (B.regions r U) := by
  ext X
  simp only [vector,regions,Config.miss,mem_ofPred_eq,mem_preimage,mem_univ_pi,avoid,
    B.mem_read,mem_iUnion,mem_image]
  constructor
  · rintro h _ hx ⟨i,z,hz,rfl⟩
    exact h i z hx hz
  · exact fun h i z hz hu => h _ hz ⟨i,z,hu,rfl⟩

omit [MeasurableSpace G] [BorelSpace G] in
lemma regions_bounded (r : Fin n → G) (U : Fin n → Set B.H) : Config.bounded (B.regions r U) :=
  ⟨⋃ i, range (B.atPoint (r i)),isCompact_iUnion (fun i => B.compact_range (r i)),
    iUnion_mono fun _ => image_subset_range _ _⟩

lemma regions_meas (hU : ∀ i, MeasurableSet (U i)) (r : Fin n → G) :
    MeasurableSet (B.regions r U) :=
  MeasurableSet.iUnion fun i => (B.embedding _).measurableSet_image' (hU i)

omit [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] in
lemma separated (hr : Injective (fun i => (QuotientGroup.mk (r i) : G ⧸ B.H)))
    (U : Fin n → Set B.H) :
    Pairwise (fun i j => Disjoint (B.atPoint (r i) '' U i) (B.atPoint (r j) '' U j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,_,rfl⟩ ⟨y,_,eq⟩
  exact hij (hr ((B.at_class _ x).symm.trans
    ((congrArg (fun g => (QuotientGroup.mk g : G ⧸ B.H)) eq.symm).trans (B.at_class _ y))))

variable (η : Measure G) [η.IsHaarMeasure]

lemma regions_volume (hr : Injective (fun i => (QuotientGroup.mk (r i) : G ⧸ B.H)))
    (hU : ∀ i, MeasurableSet (U i)) :
    η.real (B.regions r U) = ∑ i, η.real B.H * (B.normalized η).real (U i) := by
  unfold regions
  rw [measureReal_iUnion_fintype (B.separated hr U)
    (fun i => (B.embedding _).measurableSet_image' (hU i))
    (fun i => (measure_mono (image_subset_range _ _)).trans_lt
      (B.compact_range _).measure_lt_top |>.ne)]
  simp only [B.translate_volume]

variable [SecondCountableTopology G] [T2Space G] [WeaklyLocallyCompactSpace G]
  (hnd : ¬ DiscreteTopology G)

omit [WeaklyLocallyCompactSpace G] in
lemma vector_meas (r : Fin n → G) : Measurable (B.vector r) :=
  Measurable.of_eval fun i => B.read_meas (r i)

include hnd in
lemma void_product {a : ℝ} (ha : 0 < a)
    (hr : Injective (fun i => (QuotientGroup.mk (r i) : G ⧸ B.H)))
    (hU : ∀ i, MeasurableSet (U i)) :
    ENNReal.ofReal (Real.exp (-a * η.real (B.regions r U))) =
      ∏ i, process (B.normalized η) (a*η.real B.H) (avoid (U i)) := by
  have := B.countableTopology
  have := B.standard
  have := B.probability η
  have := B.diffuse η hnd
  have hp := mul_pos ha (B.volume_pos η)
  rw [B.regions_volume η hr hU, Finset.mul_sum]
  have step (s : Finset (Fin n)) :
      ENNReal.ofReal (Real.exp (∑ i ∈ s, -a * (η.real B.H * (B.normalized η).real (U i)))) =
        ∏ i ∈ s, process (B.normalized η) (a*η.real B.H) (avoid (U i)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi,Real.exp_add,
        ENNReal.ofReal_mul (Real.exp_pos _).le,ih,process_avoid hp.le (hU i),
        show -a * (η.real B.H * (B.normalized η).real (U i)) =
          -(a * η.real B.H) * (B.normalized η).real (U i) by ring]
  exact step _

include hnd in
lemma vector_law {a : ℝ} (ha : 0 < a)
    (hr : Injective (fun i => (QuotientGroup.mk (r i) : G ⧸ B.H)))
    {μ : Measure (Config G)} (hμ : Config.Poisson η a μ) :
    μ.map (B.vector r) =
      Measure.pi (fun _ : Fin n => process (B.normalized η) (a * η.real B.H)) := by
  have := B.countableTopology
  have := B.standard
  have := B.probability η
  have m := process_probability (B.normalized η) (mul_pos ha (B.volume_pos η)).le
  symm
  refine Measure.pi_eq_generateFrom (C := fun _ => avoidClass B.H)
    (fun _ => avoid_generate.symm) (fun _ => avoid_pi) ?_ ?_
  · intro i
    exact ⟨fun _ => univ,fun _ => ⟨∅,MeasurableSet.empty,avoid_empty.symm⟩,
      fun _ => measure_lt_top _ _,Set.eq_univ_of_forall fun x => mem_iUnion.mpr ⟨0,mem_univ x⟩⟩
  · intro T hT
    change ∀ i, ∃ V : Set B.H, MeasurableSet V ∧ T i = avoid V at hT
    choose U hU he using hT
    rw [show T = fun i => avoid (U i) from funext he,Measure.map_apply (B.vector_meas r)
      (MeasurableSet.univ_pi (fun i => avoid_meas (hU i))), B.vector_void,
      hμ.void _ (B.regions_meas hU r) (B.regions_bounded r U)]
    exact B.void_product η hnd ha hr hU


include hnd in
/-- The full joint law of every finite set of cosets after applying a
deterministic measurable equivariant block rule. -/
theorem vector_out {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {F : Cloud B.H → Cloud B.H} (hf : Thinning (lefts B.H) F)
    (hfLaw : (process (B.normalized η) (a * η.real B.H)).map F =
      process (B.normalized η) (b * η.real B.H))
    (hr : Injective (fun i => (QuotientGroup.mk (r i) : G ⧸ B.H)))
    {μ : Measure (Config G)} (hμ : Config.Poisson η a μ) :
    (μ.map (B.run F)).map (B.vector r) =
      Measure.pi (fun _ : Fin n => process (B.normalized η) (b * η.real B.H)) := by
  have := B.countableTopology
  have := B.standard
  have := B.probability η
  let M := process (B.normalized η) (a * η.real B.H)
  let N := process (B.normalized η) (b * η.real B.H)
  have : IsProbabilityMeasure N := process_probability _ (mul_pos hb (B.volume_pos η)).le
  have mp : MeasurePreserving F M N := ⟨hf.meas,hfLaw⟩
  have mpPi := measurePreserving_pi (fun _ : Fin n => M) (fun _ => N)
    (f := fun _ => F) (fun _ => mp)
  have he : B.vector r ∘ B.run F =
      (fun (Y : Fin n → Cloud B.H) i => F (Y i)) ∘ B.vector r := by
    funext X i
    exact B.run_read hf _ _
  rw [Measure.map_map (B.vector_meas r) (B.run_meas hf),he,
    ← Measure.map_map mpPi.measurable (B.vector_meas r),B.vector_law η hnd ha hr hμ]
  exact mpPi.map_eq

include hnd in
theorem run_poisson {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {F : Cloud B.H → Cloud B.H} (hf : Thinning (lefts B.H) F)
    (hfLaw : (process (B.normalized η) (a * η.real B.H)).map F =
      process (B.normalized η) (b * η.real B.H))
    {μ : Measure (Config G)} (hμ : Config.Poisson η a μ) :
    Config.Poisson η b (μ.map (B.run F)) := by
  have := B.countableTopology
  have := B.standard
  have := B.probability η
  have := process_probability (B.normalized η) (mul_pos hb (B.volume_pos η)).le
  refine ⟨(Measure.isProbabilityMeasure_map_iff (B.run_meas hf).aemeasurable).mpr
    hμ.probability,?_⟩
  rintro W hw ⟨K,hk,sub⟩
  obtain ⟨m,s,hs,cov⟩ := B.cover hk
  let V : Fin m → Set B.H := fun i => B.atPoint (s i) ⁻¹' W
  have hV (i) : MeasurableSet (V i) := hw.preimage (B.embedding _).measurable
  have eq : B.regions s V = W := by
    apply Set.Subset.antisymm
    · exact iUnion_subset (fun i => image_preimage_subset _ _)
    · intro z hz
      obtain ⟨i,y,rfl⟩ := cov z (sub hz)
      exact mem_iUnion.mpr ⟨i,y,hz,rfl⟩
  rw [← eq,← B.vector_void,← Measure.map_apply (B.vector_meas s)
    (MeasurableSet.univ_pi (fun i => avoid_meas (hV i))),
    B.vector_out η hnd ha hb hf hfLaw hs hμ,Measure.pi_pi,
    B.void_product η hnd hb hs hV]

end Block
end PoissonGroups
