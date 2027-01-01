module

public import UniformBalls

@[expose] public section

/-!
# Full isometries of arbitrary flat tori

The lattice is a discrete additive subgroup with compact quotient.
The norm on the quotient is the standard infimum norm. The argument
does not require a preferred basis or rectangular fundamental domain.
-/
open MeasureTheory Set Filter Metric IIDCloud
noncomputable section
namespace EquivariantThinning
namespace Flat
open Counts

lemma exchange {M : Type*} [NormedAddCommGroup M] [MeasurableSpace M] [BorelSpace M]
    (x y : M) (_ : x ≠ y) : ∃ g ∈ isometries M, g x = y ∧ g y = x := by
  refine ⟨MeasurableEquiv.subLeft (x+y),(IsometryEquiv.subLeft (x+y)).isometry,?_,?_⟩
  · change x + y - x = y
    exact add_sub_cancel_left _ _
  · change x + y - y = x
    exact add_sub_cancel_right _ _

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
variable (L : AddSubgroup E) [DiscreteTopology L]

lemma preimage_null (r : ℝ) :
    volume {z : E | ‖(z : E ⧸ L)‖ = r} = 0 := by
  have c : IsClosed (L : Set E) := AddSubgroup.isClosed_of_discreteTopology
  have p : ProperSpace E := FiniteDimensional.proper ℝ E
  have count : Countable L := TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  have z : volume (⋃ v : L, sphere (v : E) r) = 0 :=
    measure_iUnion_null fun v => Measure.addHaar_sphere volume _ _
  refine measure_mono_null ?_ z
  intro x hx
  change ‖(x : E ⧸ L)‖ = r at hx
  rw [QuotientAddGroup.norm_mk] at hx
  obtain ⟨v,hv,e⟩ := c.exists_infDist_eq_dist ⟨0,L.zero_mem⟩ x
  exact mem_iUnion.mpr ⟨⟨v,hv⟩,e.symm.trans hx⟩

variable [CompactSpace (E ⧸ L)] [MeasurableSpace (E ⧸ L)] [BorelSpace (E ⧸ L)]
variable (ν : Measure (E ⧸ L)) [Measure.IsAddHaarMeasure ν]

lemma distance_null (x : E ⧸ L) (r : ℝ) :
    ν {y | dist x y = r} = 0 := by
  let π : E →+ E ⧸ L := QuotientAddGroup.mk' L
  have cont : Continuous π := QuotientAddGroup.continuous_mk
  let A := {y | dist x y = r}
  have m : MeasurableSet A :=
    measurableSet_eq_fun (continuous_const.dist continuous_id).measurable measurable_const
  have n (y : E ⧸ L) : volume {z : E | y + π z ∈ A} = 0 := by
    obtain ⟨w,hw⟩ := QuotientAddGroup.mk_surjective (x - y)
    have e : π w = x - y := hw
    have q : {z : E | y + π z ∈ A} =
        (fun z : E => z + -w) ⁻¹' {z : E | ‖(z : E ⧸ L)‖ = r} := by
      ext z
      change dist x (y + π z) = r ↔ ‖π (z + -w)‖ = r
      rw [dist_comm,dist_eq_norm,map_add,map_neg,e,
        show y + π z - x = π z + -(x-y) by abel]
    rw [q,measure_preimage_add_right,preimage_null]
  have mm : Measurable (fun p : (E ⧸ L) × E => p.1 + π p.2) :=
    (continuous_fst.add (cont.comp continuous_snd)).measurable
  have all : ∀ᵐ p ∂ν.prod (volume : Measure E), p.1 + π p.2 ∉ A := by
    apply (Measure.ae_prod_iff_ae_ae (m.preimage mm).compl).mpr
    filter_upwards with y
    change ∀ᵐ z ∂(volume : Measure E), y + π z ∉ A
    simpa only [ae_iff,not_not] using n y
  have sw : MeasurePreserving Prod.swap ((volume : Measure E).prod ν)
      (ν.prod (volume : Measure E)) := Measure.measurePreserving_swap
  obtain ⟨z,hz⟩ := (Measure.ae_ae_of_ae_prod (sw.quasiMeasurePreserving.ae all)).exists
  rw [← measure_preimage_add_right ν (π z)]
  change ν {y | y + π z ∈ A} = 0
  simpa only [ae_iff,Prod.swap_prod_mk,not_not] using hz

lemma statistic : PairStatistic ν (isometries (E ⧸ L)) := by
  refine ⟨fun p => dist p.1 p.2,measurable_fst.dist measurable_snd,?_,dist_comm,?_⟩
  · filter_upwards with x
    intro t
    simpa only [ae_iff,not_not] using distance_null L ν x t
  · intro g hg x y
    exact Isometry.dist_eq hg x y

lemma diffuse : NullSingletonClass ν where
  measure_singleton x := measure_mono_null (singleton_subset_iff.mpr (dist_self x))
    (distance_null L ν x 0)

variable [IsProbabilityMeasure ν]

theorem isometry_criterion {p q : Counts.Seq} (hp : Law p) (hq : Law q) :
    Feasible ν (isometries (E ⧸ L)) p q ↔ Criterion p q 1 := by
  have simple := diffuse L ν
  have sb : StandardBorelSpace (E ⧸ L) := by infer_instance
  rw [Feasible,thinning_iff (iso_preserving ν) (statistic L ν) hp hq,tau_of_swap ν exchange]

/-- The flat torus clause of Corollary 2.3. -/
theorem torus_isometries {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Feasible ν (isometries (E ⧸ L)) (pois a) (pois b) ↔
      Criterion (pois a) (pois b) 1 :=
  isometry_criterion L ν (pois_law ha) (pois_law hb)

end Flat
end EquivariantThinning
