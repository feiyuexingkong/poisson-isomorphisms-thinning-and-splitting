module

public import SlotInverse
public import ActiveHierarchy
public import UnpackCells

@[expose] public section

/-!
# Probability part of the universal isomorphism

The side conditions are on the spatial construction. They concern
recognition of slots, the cell partition and ancestry. Neither an
isomorphism nor a coupling of the input laws is assumed.
-/
open MeasureTheory Set Function Filter ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
namespace UniversalPoisson
open Config Sites UniversalPoisson.Tree UniversalPoisson.Tree.Forest

variable {E T H I V Z W : Type*} [MetricSpace E] [MeasurableSpace E]
    [MeasurableSpace T] [MeasurableSpace H] [MeasurableSpace V] [MeasurableSpace Z]
    [MeasurableSpace W] [StandardBorelSpace H] [StandardBorelSpace Z] [Nonempty Z]
    [StandardBorelSpace E] [SecondCountableTopology E] [OpensMeasurableSpace E]
    [Nonempty E] [Countable I] {η : Measure E} [SFinite η] [NullSingletonClass η]
    {P : ℝ≥0 → Measure (Config E)}
    (hp : ∀ r, 0 < r → Poisson η r (P r))
    (s : Slots η I H T) (g : ∀ r, 0 < r → ∀ᵐ x ∂P r, x ∈ s.good)

include hp g

theorem common_product {A : V → Set E} (o : Observations E V Z A)
    {b : ℝ≥0} (hb : 0 < b) {k : H → I → V} (mk : Measurable k)
    (cells : ∀ r, 0 < r → ∀ᵐ w ∂(P r).map s.publicData, Partition (P b) A (k w)) :
    ∃ Ψ : Config E → Config E × Config E, Measurable Ψ ∧
      ∀ r, 0 < r → IsoAt (P r) ((P r).prod (P b)) Ψ := by
  have := (hp b hb).prob
  obtain ⟨U,mu,h⟩ := o.same_unpack (hp b hb) mk
  refine ⟨adjoin s.display s.restore U,?_,?_⟩
  · have m := mu.comp s.display_meas
    exact (s.restore_meas.comp (m.fst.prodMk m.snd.snd)).prodMk m.snd.fst
  intro r hr
  have := (hp r hr).prob
  have pr : IsProbabilityMeasure ((P r).map s.publicData) := by
    constructor
    rw [Measure.map_apply s.data_meas MeasurableSet.univ,preimage_univ,measure_univ]
  exact adjoin_iso (s.slot_iso (hp r hr) (g r hr)) (s.restore_iso (hp r hr) (g r hr))
    (h _ pr (cells r hr)).1

theorem common_absorption {A : W → Set E} (d : CellsData η A) {b : ℝ≥0} (hb : 0 < b)
    {S : Public H I → Set (I × ℕ)} {t : Public H I → I × ℕ → W}
    (ms : ∀ i, MeasurableSet {w | i ∈ S w}) (mt : Measurable t)
    (hier : ∀ᵐ w ∂((P b).map s.publicData).prod (seeds I),
      ∃ l : S w → ℕ, d.Hierarchy (t w ∘ Subtype.val) l) :
    ∀ r, 0 < r → IsoAt ((P r).prod (P b)) (P b)
      (absorb s.display s.restore fun z => d.onActive (S z.1) (t z.1) z.2) := by
  have := (hp b hb).prob
  have : IsProbabilityMeasure ((P b).map s.publicData) := by
    constructor
    rw [Measure.map_apply s.data_meas MeasurableSet.univ,preimage_univ,measure_univ]
  intro r hr
  have := (hp r hr).prob
  exact absorb_iso (s.slot_iso (hp b hb) (g b hb)) (s.restore_iso (hp b hb) (g b hb))
    (d.active_random hp ms mt hier hr)

theorem probability_construction {A : V → Set E} (o : Observations E V Z A)
    {B : W → Set E} (d : CellsData η B) {b : ℝ≥0} (hb : 0 < b)
    {k : H → I → V} (mk : Measurable k)
    (cells : ∀ r, 0 < r → ∀ᵐ w ∂(P r).map s.publicData, Partition (P b) A (k w))
    {S : Public H I → Set (I × ℕ)} {t : Public H I → I × ℕ → W}
    (ms : ∀ i, MeasurableSet {w | i ∈ S w}) (mt : Measurable t)
    (hier : ∀ᵐ w ∂((P b).map s.publicData).prod (seeds I),
      ∃ l : S w → ℕ, d.Hierarchy (t w ∘ Subtype.val) l) :
    ∃ (F : Config E → Config E) (G : Ioi (0 : ℝ≥0) × Config E → Config E),
      Measurable F ∧ Measurable G ∧ ∀ r : Ioi (0 : ℝ≥0),
      IsoAt (P r) (P b) F ∧ (∀ᵐ x ∂P r, G (r,F x) = x) ∧
        (∀ᵐ y ∂P b, F (G (r,y)) = y) := by
  obtain ⟨Ψ,_,hΨ⟩ := common_product hp s g o hb mk cells
  let F := (absorb s.display s.restore fun z => d.onActive (S z.1) (t z.1) z.2) ∘ Ψ
  have iso (r) (hr : 0 < r) : IsoAt (P r) (P b) F :=
    (common_absorption hp s g d hb ms mt hier r hr).comp (hΨ r hr)
  have mf := (iso b hb).mp.measurable
  let K := familyKernel (P := fun r : Ioi (0 : ℝ≥0) => P r) measurable_subtypeVal
    (fun r => hp r r.property)
  have : Nonempty (Config E) := ⟨ofCloud ∅⟩
  obtain ⟨G,mg,hg⟩ := joint_inverse K mf (fun r => (iso r r.property).inverse)
  refine ⟨F,G,mf,mg,fun r => ⟨iso r r.property,hg r,?_⟩⟩
  rw [← (iso r r.property).mp.map_eq]
  have m : Measurable (fun y => F (G (r,y))) := mf.comp (mg.comp measurable_prodMk_left)
  apply (ae_map_iff mf.aemeasurable (measurableSet_eq_fun m measurable_id)).mpr
  exact (hg r).mono fun _ he => congrArg F he

end UniversalPoisson
