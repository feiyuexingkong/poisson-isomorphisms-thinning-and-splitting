module

public import CubeIff
public import PriceOptimal
public import SphereCriteria
public import FlatTorus

@[expose] public section

/-!
# The unit-valued code and the specialization of the minimum distance

These statements record the exact range in Theorem 3.1 and the cases
in Theorem 5.2 with no singleton restriction on the optimizers.
-/
open MeasureTheory Set Filter IIDCloud Module
noncomputable section
namespace EquivariantThinning
open Counts

namespace Cube

theorem unit_cut_theorem {I S : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    [MeasurableSpace S] {μ : I → Measure S} [∀ i, IsProbabilityMeasure (μ i)]
    {G : Set (S ≃ᵐ S)} (hG : ∀ g ∈ G, ∀ i, MeasurePreserving g (μ i) (μ i)) :
    ((∃ z, Measurable z ∧ Invariant G z ∧ (∀ x, z x ∈ Icc (0:ℝ) 1) ∧
      DiffuseCode μ z) ↔ Cuts μ G) ∧
    (Cuts μ G ↔ ∃ U, UniformCode μ G U) := by
  obtain ⟨a,b⟩ := invariant_cut_theorem hG
  refine ⟨⟨fun ⟨z,m,i,_,d⟩ => a.mp ⟨z,m,i,d⟩,fun h => ?_⟩,b⟩
  obtain ⟨z,u⟩ := b.mp h
  exact ⟨z,u.1,u.2.1,u.2.2.1,diffuse_of_uniform u⟩

end Cube

namespace TV

variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
  {ν : Measure S} [IsProbabilityMeasure ν] [NullSingletonClass ν]
  {p q : Counts.Seq} {G : Set (S ≃ᵐ S)}

theorem best_nonexcess (hG : ∀ g ∈ G, MeasurePreserving g ν ν) (hd : PairStatistic ν G)
    (hp : Law p) (hq : Law q) (hc : Criterion p q 0) (h : p 2 ≤ q 2) :
    IsLeast {d : ℝ | ∃ T, Thinning G T ∧ loss ν p q T = d} 0 ∧ best ν G p q = 0 := by
  obtain ⟨T,t,_,v⟩ := price_upper hG hd hp hq hc
  rw [price,ite_eq_right h.not_gt] at v
  refine ⟨⟨⟨T,t,v.antisymm dist_nonneg⟩,?_⟩,le_antisymm ((best_le t).trans v)
    (le_best fun _ _ => dist_nonneg)⟩
  rintro _ ⟨_,_,rfl⟩
  exact dist_nonneg

theorem swap_price (hG : ∀ g ∈ G, MeasurePreserving g ν ν) (hd : PairStatistic ν G)
    (swap : ∀ x y : S, x ≠ y → ∃ g ∈ G, g x = y ∧ g y = x)
    (hp : Law p) (hq : Law q) (hc : Criterion p q 0) :
    best ν G p q = price p q 1 ∧
      IsLeast {d : ℝ | ∃ T, Thinning G T ∧ loss ν p q T = d} (price p q 1) := by
  have tr : ∀ x y : S, x ≠ y → ∃ g ∈ G, g x = y := by
    intro x y h
    obtain ⟨g,m,e,_⟩ := swap x y h
    exact ⟨g,m,e⟩
  rw [← tau_of_swap ν swap]
  have e := best_price_transitive hG hd hp hq hc tr
  obtain ⟨T,t,_,v⟩ := (price_attained hG hd hp hq hc).1
  refine ⟨e,⟨T,t,v⟩,?_⟩
  rintro _ ⟨_,u,rfl⟩
  exact e.ge.trans (best_le u)

end TV

namespace Sphere
open TV

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {p q : Counts.Seq}

theorem isometry_price (hd : 2 ≤ finrank ℝ E)
    (hp : Law p) (hq : Law q) (hc : Criterion p q 0) :
    best (surface E) (isometries E) p q = price p q 1 := by
  have : Nontrivial E := finrank_pos_iff.mp (by omega : 0 < finrank ℝ E)
  have := surface_diffuse hd
  exact (swap_price (all_preserving (Set.Subset.refl _))
    (statistic hd (Set.Subset.refl _)) isometries_swap hp hq hc).1

theorem rotation_price (hd : 3 ≤ finrank ℝ E)
    (hp : Law p) (hq : Law q) (hc : Criterion p q 0) :
    best (surface E) (rotations E) p q = price p q 1 := by
  have : Nontrivial E := finrank_pos_iff.mp (by omega : 0 < finrank ℝ E)
  have := surface_diffuse (by omega : 2 ≤ finrank ℝ E)
  exact (swap_price (all_preserving rotations_sub)
    (statistic (by omega : 2 ≤ finrank ℝ E) rotations_sub) (rotations_swap hd) hp hq hc).1

end Sphere

namespace Flat
open TV

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  (L : AddSubgroup E) [DiscreteTopology L]
  [CompactSpace (E ⧸ L)] [MeasurableSpace (E ⧸ L)] [BorelSpace (E ⧸ L)]
  (ν : Measure (E ⧸ L)) [Measure.IsAddHaarMeasure ν] [IsProbabilityMeasure ν]
  {p q : Counts.Seq}

theorem torus_price (hp : Law p) (hq : Law q) (hc : Criterion p q 0) :
    best ν (isometries (E ⧸ L)) p q = price p q 1 := by
  have := diffuse L ν
  exact (swap_price (iso_preserving ν) (statistic L ν) exchange hp hq hc).1

end Flat
end EquivariantThinning
