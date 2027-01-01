module

public import PoissonExistence
public import PoissonCounts
public import Window
public import Mathlib.Topology.Algebra.IsUniformGroup.Basic

@[expose] public section

/-!
# Bounded-window splitting stated on explicit Poisson probability spaces

For each positive rate the constructed measure is the unique law given
by independent Poisson counts. The two maps preserve the specified
probability measures separately.
-/

open MeasureTheory Set Filter Function TopologicalSpace
open scoped ENNReal Topology Uniformity

noncomputable section
namespace PoissonGroups

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G] [WeaklyLocallyCompactSpace G]

lemma group_standard (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [MeasurableSpace G] [BorelSpace G]
    [SecondCountableTopology G] [WeaklyLocallyCompactSpace G] : StandardBorelSpace G := by
  let : UniformSpace G := IsTopologicalGroup.rightUniformSpace G
  have : IsRightUniformGroup G := { uniformity_eq := rfl }
  have : (𝓤 G).IsCountablyGenerated := Filter.comap.isCountablyGenerated
    (𝓝 (1 : G)) (fun p : G × G => p.2 * p.1⁻¹)
  have := IsRightUniformGroup.completeSpace_of_weaklyLocallyCompactSpace G
  infer_instance

variable (B : Block G) (η : Measure G) [η.IsHaarMeasure] {a b : ℝ}

omit [SecondCountableTopology G] in
lemma haar_diffuse (hnd : ¬ DiscreteTopology G) : NullSingletonClass η := by
  have : (𝓝[≠] (1:G)).NeBot := ⟨fun h => hnd
    (discreteTopology_iff_isOpen_singleton_one.mpr
      ((isOpen_singleton_iff_punctured_nhds 1).mpr h))⟩
  infer_instance

theorem Block.law_iff (hnd : ¬ DiscreteTopology G) (ha : 0 < a)
    (μ : Measure (Config G)) :
    μ = B.law η a ↔ IsProbabilityMeasure μ ∧ Config.CountLaw η a μ ∧ Config.IndependentCounts μ := by
  have := group_standard G
  have := haar_diffuse η hnd
  rw [← Config.poisson_iff_counts ha.le]
  exact ⟨fun e => e.symm ▸ B.poisson η hnd ha,
    fun hm => hm.unique (B.poisson η hnd ha)⟩

theorem Block.bounded_window_laws (hnd : ¬ DiscreteTopology G) (hb : 0 < b) (hle : b ≤ a)
    (hv : 9*a / b^2 ≤ η.real B.H) :
    ∃ A C, WindowSplit η a b B.H A C ∧
      MeasurePreserving A (B.law η (a+b)) (B.law η a) ∧
      MeasurePreserving C (B.law η (a+b)) (B.law η b) := by
  obtain ⟨A,C,s⟩ := bounded_window_split η hnd B.H B.op B.cp hb hle hv
  have ha := hb.trans_le hle
  obtain ⟨la,lc⟩ := s.laws _ (B.poisson η hnd (add_pos ha hb))
  exact ⟨A,C,s,⟨s.measA,la.unique (B.poisson η hnd ha)⟩,
    ⟨s.measB,lc.unique (B.poisson η hnd hb)⟩⟩

end PoissonGroups
