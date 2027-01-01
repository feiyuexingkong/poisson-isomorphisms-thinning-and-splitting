module

public import RunMarks

@[expose] public section

/-!
# Product volume on a marked coset

The restriction of Haar measure times the mark law to a coset is
the translated normalized product measure multiplied by the block
volume. Finite disjoint covers therefore add the local exponents.
-/

open MeasureTheory Set Function Filter TopologicalSpace IIDCloud
open UniversalPoisson.Codes FinitePoissonSplitting
open scoped ENNReal Pointwise

noncomputable section
namespace PoissonGroups
namespace Block

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] (B : Block G)
  (η : Measure G) [η.IsHaarMeasure] {n : ℕ} {r : Fin n → G}

lemma chart_volume (g : G) :
    η.restrict (range (B.atPoint g)) = η B.H • (B.normalized η).map (B.atPoint g) := by
  have := B.probability η
  ext U mu
  have q := B.translate_volume η g (B.atPoint g ⁻¹' U)
  rw [image_preimage_eq_inter_range] at q
  have ne : η (U ∩ range (B.atPoint g)) ≠ ∞ :=
    ((measure_mono inter_subset_right).trans_lt (B.compact_range g).measure_lt_top).ne
  rw [Measure.restrict_apply mu,smul_apply,smul_eq_mul,
    Measure.map_apply (B.embedding _).measurable mu,← ofReal_measureReal ne,q,
    ENNReal.ofReal_mul measureReal_nonneg,ofReal_measureReal (B.finite_volume η),
    ofReal_measureReal (measure_ne_top _ _)]

lemma mark_volume [SFinite η] (g : G) :
    (η.prod unitLaw).restrict (Prod.fst ⁻¹' range (B.atPoint g)) =
      η B.H • ((B.normalized η).prod unitLaw).map (B.markChart g) := by
  have q := Measure.prod_restrict (μ := η) (ν := unitLaw) (range (B.atPoint g)) univ
  rw [Measure.restrict_univ,B.chart_volume η,Measure.prod_smul_left] at q
  have e : range (B.atPoint g) ×ˢ (univ : Set ℝ) = Prod.fst ⁻¹' range (B.atPoint g) := by
    ext p
    simp
  rw [e] at q
  rw [← q,markChart,← Measure.map_prod_map _ _ (B.embedding _).measurable measurable_id,
    Measure.map_id]

variable [SecondCountableTopology G] [T2Space G] [WeaklyLocallyCompactSpace G]

lemma mark_volume_sum {U : Set (G × ℝ)} (mu : MeasurableSet U) (bu : Config.bounded U)
    (hr : Injective (fun i => (QuotientGroup.mk (r i) : G ⧸ B.H)))
    (cov : ∀ p ∈ U, ∃ i y, B.atPoint (r i) y = p.1) :
    (η.prod unitLaw).real U =
      ∑ i, η.real B.H * ((B.normalized η).prod unitLaw).real (B.markChart (r i) ⁻¹' U) := by
  have := B.countableTopology
  let W (i) := U ∩ (Prod.fst ⁻¹' range (B.atPoint (r i)))
  have e : U = ⋃ i, W i := by
    ext p
    constructor
    · intro hp
      obtain ⟨i,y,h⟩ := cov p hp
      exact mem_iUnion.mpr ⟨i,hp,y,h⟩
    intro hp
    obtain ⟨i,h⟩ := mem_iUnion.mp hp
    exact h.1
  have sep : Pairwise (Disjoint on W) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro p ⟨_,⟨x,hx⟩⟩ ⟨_,⟨y,hy⟩⟩
    exact hij (hr ((B.at_class _ x).symm.trans
      ((congrArg (fun g => (QuotientGroup.mk g : G ⧸ B.H)) (hx.trans hy.symm)).trans
        (B.at_class _ y))))
  have mw (i) : MeasurableSet (W i) :=
    mu.inter ((B.compact_range _).measurableSet.preimage measurable_fst)
  have fw (i) : (η.prod unitLaw) (W i) ≠ ∞ := (bu.mono inter_subset_left).ne_top
  calc
    _ = ∑ i, (η.prod unitLaw).real (W i) := by
      rw [e,measureReal_iUnion_fintype sep mw fw]
    _ = _ := by
      refine Finset.sum_congr rfl ?_
      intro i _
      unfold W
      rw [← measureReal_restrict_apply mu,B.mark_volume η,measureReal_def,smul_apply,
        smul_eq_mul,ENNReal.toReal_mul,Measure.map_apply (B.markChart_cont _).measurable mu]
      rfl

lemma mark_void_product (hnd : ¬ DiscreteTopology G) {b : ℝ} (hb : 0 < b)
    {U : Set (G × ℝ)} (mu : MeasurableSet U) (bu : Config.bounded U)
    (hr : Injective (fun i => (QuotientGroup.mk (r i) : G ⧸ B.H)))
    (cov : ∀ p ∈ U, ∃ i y, B.atPoint (r i) y = p.1) :
    ENNReal.ofReal (Real.exp (-b * (η.prod unitLaw).real U)) =
      ∏ i, process ((B.normalized η).prod unitLaw) (b*η.real B.H)
        (avoid (B.markChart (r i) ⁻¹' U)) := by
  have := B.countableTopology
  have := B.standard
  have := B.probability η
  have := B.diffuse η hnd
  have hp := mul_pos hb (B.volume_pos η)
  rw [B.mark_volume_sum η mu bu hr cov,Finset.mul_sum]
  let ν := (B.normalized η).prod unitLaw
  let V := fun i => B.markChart (r i) ⁻¹' U
  have step (s : Finset (Fin n)) :
      ENNReal.ofReal (Real.exp (∑ i ∈ s, -b * (η.real B.H * ν.real (V i)))) =
      ∏ i ∈ s, process ν (b*η.real B.H) (avoid (V i)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      have mv : MeasurableSet (V i) := mu.preimage (B.markChart_cont _).measurable
      rw [Finset.sum_insert hi,Finset.prod_insert hi,Real.exp_add,
        ENNReal.ofReal_mul (Real.exp_pos _).le,ih,process_avoid hp.le mv,
        show -b * (η.real B.H * ν.real (V i)) =
          -(b * η.real B.H) * ν.real (V i) by ring]
  exact step _

end Block
end PoissonGroups
