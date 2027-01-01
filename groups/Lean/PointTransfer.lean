module

public import PointMembership
public import InsertPoint

@[expose] public section

/-!
# Null-set transfer for distinguished points

The forward implication permits arbitrary null sets. The reverse
implication treats an arbitrary measurable thinning, using only
the indicator that it keeps the distinguished point.
-/

open MeasureTheory MeasurableSpace Set Filter Function TopologicalSpace
open scoped ENNReal Topology

noncomputable section
namespace PoissonGroups
namespace Config

variable {S : Type*} [TopologicalSpace S] [SigmaCompactSpace S]

lemma countable_pts (X : Config S) : X.pts.Countable := by
  have h : (⋃ n, X.pts ∩ compactCovering S n).Countable :=
    Set.countable_iUnion fun n => (X.finite _ (isCompact_compactCovering S n)).countable
  apply h.mono
  intro z hz
  obtain ⟨n,hn⟩ := exists_mem_compactCovering z
  exact mem_iUnion.mpr ⟨n,hz,hn⟩

variable [SecondCountableTopology S] [T2Space S] [MeasurableSpace S] [BorelSpace S]
  [StandardBorelSpace S] [WeaklyLocallyCompactSpace S]
  {η : Measure S} [IsFiniteMeasureOnCompacts η] [NullSingletonClass η] [SFinite η]
  {μ : Measure (Config S)} {a : ℝ}

lemma Poisson.ae_insert [Group S] [IsTopologicalGroup S] (hm : Poisson η a μ)
    (ha : 0 < a) {p : Config S → Prop} (hp : ∀ᵐ X ∂μ, p X) :
    ∀ᵐ t ∂η.prod μ, p (insertPoint t) := by
  have := hm.probability
  have ne : ∀ᵐ t ∂η.prod μ, t.1 ∉ t.2.pts := by
    have n : ∀ᵐ t ∂μ.prod η, t.2 ∉ t.1.pts := by
      apply (Measure.ae_prod_iff_ae_ae ((member.preimage measurable_swap).compl)).mpr
      filter_upwards with X
      exact measure_eq_zero_iff_ae_notMem.mp (X.countable_pts.measure_zero η)
    exact Measure.measurePreserving_swap.quasiMeasurePreserving.ae n
  have step : ∀ᵐ t ∂η.prod μ, ∀ D ∈ countableBasis S, bounded D →
      t.1 ∈ D ∧ t.2 ∈ miss D → p (insertPoint t) := by
    apply (ae_ball_iff (countable_countableBasis S)).mpr
    intro D md
    by_cases bd : bounded D
    · have hd := ((isBasis_countableBasis S).isOpen md).measurableSet
      have raw := ae_restrict_of_ae (s := count D ⁻¹' {1}) hp
      rw [← hm.single_insert ha.le hd bd,
        Measure.ae_ennreal_smul_measure_iff (ENNReal.ofReal_pos.mpr ha).ne',
        Measure.prod_restrict] at raw
      have h := (ae_restrict_iff' (hd.prod (miss_meas hd bd))).mp
        (ae_of_ae_map measurable_insertPoint.aemeasurable raw)
      filter_upwards [h] with t ht using fun _ h' => ht h'
    exact ae_of_all _ fun _ h => (bd h).elim
  filter_upwards [ne,step] with t ht hs
  obtain ⟨D,md,bd,hz,only⟩ := isolate t.1 t.2
  exact hs D md bd ⟨hz,fun z hy hd => ht ((only z hy hd) ▸ hy)⟩

omit [SigmaCompactSpace S] [SecondCountableTopology S] [T2Space S] [MeasurableSpace S]
  [BorelSpace S] [StandardBorelSpace S] [WeaklyLocallyCompactSpace S] in
lemma test_unique {F : Config S → Config S} {D : Set S} {X : Config S} {z : S}
    (sub : (F X).pts ⊆ X.pts) (hz : z ∈ D) (only : ∀ y ∈ X.pts, y ∈ D → y = z) :
    z ∈ (F X).pts ↔ F X ∉ miss D := by
  constructor
  · exact fun h no => no _ h hz
  intro h
  by_contra hz'
  exact h (fun y hy yd => hz' ((only y (sub hy) yd) ▸ hy))

omit [SigmaCompactSpace S] in
theorem Poisson.all_points (hm : Poisson η a μ) (ha : 0 < a)
    {F : Config S → Config S} (mf : Measurable F)
    (sub : ∀ᵐ X ∂μ, (F X).pts ⊆ X.pts)
    {c : Prop} (ins : ∀ᵐ t ∂η.prod μ, t.1 ∈ (F (insertPoint t)).pts ↔ c) :
    ∀ᵐ X ∂μ, ∀ z ∈ X.pts, z ∈ (F X).pts ↔ c := by
  have := hm.probability
  have step : ∀ᵐ X ∂μ, ∀ D ∈ countableBasis S, bounded D →
      count D X = 1 → (F X ∉ miss D ↔ c) := by
    apply (ae_ball_iff (countable_countableBasis S)).mpr
    intro D md
    by_cases bd : bounded D
    · have hd := ((isBasis_countableBasis S).isOpen md).measurableSet
      have ev : ∀ᵐ X ∂μ.restrict (count D ⁻¹' {1}), F X ∉ miss D ↔ c := by
        have raw := ae_restrict_of_ae (s := count D ⁻¹' {1}) sub
        rw [← hm.single_insert ha.le hd bd,
          Measure.ae_ennreal_smul_measure_iff (ENNReal.ofReal_pos.mpr ha).ne',
          Measure.prod_restrict] at raw ⊢
        apply (ae_map_iff measurable_insertPoint.aemeasurable
          ((mf (miss_meas hd bd)).compl.iff (MeasurableSet.const c))).mpr
        filter_upwards [ae_of_ae_map measurable_insertPoint.aemeasurable raw,
          ae_restrict_of_ae ins,ae_restrict_mem (hd.prod (miss_meas hd bd))] with t hs hi ht
        have only (y) (hy : y ∈ (insertPoint t).pts) (yd : y ∈ D) : y = t.1 :=
          mem_singleton_iff.mp ((count_put ht.1 ht.2) ▸
            (show y ∈ (put t.1 t.2).pts ∩ D from ⟨hy,yd⟩))
        exact (test_unique hs ht.1 only).symm.trans hi
      have h := (ae_restrict_iff' ((measurable_count hd bd) (measurableSet_singleton 1))).mp ev
      filter_upwards [h] with X hx using fun _ h' => hx h'
    exact ae_of_all _ fun _ h => (bd h).elim
  filter_upwards [sub,step] with X hs ht
  intro z hz
  obtain ⟨D,md,bd,zd,only⟩ := isolate z X
  have e : X.pts ∩ D = {z} := by grind
  exact (test_unique hs zd only).trans (ht D md bd (by simp [count,e]))

end Config
end PoissonGroups
