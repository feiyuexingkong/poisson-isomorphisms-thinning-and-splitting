module

public import SeedFinitary
public import BlockRestriction
public import Exhaustion

@[expose] public section

/-!
# The countable hierarchy of cosets

Each compact open subgroup in an increasing exhaustion determines a
finite partition of each of its cosets into base cosets. The tower
uses the same quotient indexing at all levels.
-/

open MeasureTheory MeasurableSpace Set Filter Function TopologicalSpace IIDCloud
open UniversalPoisson.Codes FinitePoissonSplitting
open scoped ENNReal Pointwise

noncomputable section
namespace PoissonGroups

variable {G : Type*} [Group G] [TopologicalSpace G]

structure Tower (G : Type*) [Group G] [TopologicalSpace G] where
  chain : ℕ → Block G
  mono : Monotone (fun k => ((chain k).H : Set G))
  cover : (⋃ k, ((chain k).H : Set G)) = univ

namespace Block
variable (B : Block G)

lemma place_injective : Injective (uncurry B.place) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  have eq : i = j := by simpa only [uncurry,place,B.index_at] using congrArg B.index h
  subst j
  exact Prod.ext rfl (B.at_inj _ h)

lemma placed (x : G) : ∃ z, B.place (B.index x) z = x :=
  B.in_range (B.index_rep _)

lemma index_iff (x y : G) : B.index x = B.index y ↔ x⁻¹*y ∈ B.H := QuotientGroup.eq

lemma inside_place {x y : G} :
    y ∈ range (B.atPoint x) ↔ B.index x = B.index y := by
  constructor
  · rintro ⟨z,rfl⟩
    exact (B.at_class x z).symm
  exact B.in_range

lemma translate_class (t x y : G) :
    B.index (t*x) = B.index (t*y) ↔ B.index x = B.index y := by
  rw [B.index_iff,B.index_iff,mul_inv_rev,mul_assoc,inv_mul_cancel_left]

variable [IsTopologicalGroup G]

lemma finite_image {K : Set G} (hk : IsCompact K) : (B.index '' K).Finite := by
  let : DiscreteTopology (G ⧸ B.H) := QuotientGroup.discreteTopology B.op
  exact (hk.image QuotientGroup.continuous_mk).finite_of_discrete

lemma infinite_index [NoncompactSpace G] : Infinite (G ⧸ B.H) := by
  constructor
  intro h
  have c : IsCompact (⋃ i, range (B.place i)) :=
    isCompact_iUnion fun i => B.compact_range _
  have e : (⋃ i, range (B.place i)) = univ := eq_univ_of_forall fun x =>
    mem_iUnion.mpr ⟨B.index x,B.placed x⟩
  rw [e] at c
  exact NoncompactSpace.noncompact_univ c

end Block

namespace Tower
variable (U : Tower G)

abbrev base := U.chain 0
abbrev Site := G ⧸ U.base.H

def box (x : G) (k : ℕ) := range ((U.chain k).atPoint x)

lemma class_of_base {x y : G} (h : U.base.index x = U.base.index y) (k : ℕ) :
    (U.chain k).index x = (U.chain k).index y :=
  ((U.chain k).index_iff _ _).mpr (U.mono (Nat.zero_le k) ((U.base.index_iff _ _).mp h))

lemma rep_index (x : G) (k : ℕ) :
    (U.chain k).index (U.base.rep (U.base.index x)) = (U.chain k).index x :=
  U.class_of_base (U.base.index_rep _) k

lemma index_place (i : U.Site) (z : U.base.H) (k : ℕ) :
    (U.chain k).index (U.base.place i z) = (U.chain k).index (U.base.rep i) :=
  U.class_of_base (U.base.at_class _ _) k

variable [IsTopologicalGroup G]

lemma compact_box (x : G) (k : ℕ) : IsCompact (U.box x k) :=
  (U.chain k).compact_range x

def cell (i : U.Site) (k : ℕ) :=
  (U.base.finite_image (U.compact_box (U.base.rep i) k)).toFinset

lemma mem_cell (i j : U.Site) (k : ℕ) : j ∈ U.cell i k ↔
    (U.chain k).index (U.base.rep i) = (U.chain k).index (U.base.rep j) := by
  rw [cell,Set.Finite.mem_toFinset]
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ((U.chain k).inside_place.mp hx).trans (U.rep_index x k).symm
  intro h
  exact ⟨U.base.rep j,(U.chain k).inside_place.mpr h,U.base.index_rep j⟩

def nest : Binary.Nest U.Site where
  cell := U.cell
  self i k := (U.mem_cell _ _ _).mpr rfl
  same := by
    intro i j k h
    ext r
    rw [U.mem_cell,U.mem_cell,(U.mem_cell _ _ _).mp h]
  mono := by
    intro i l k le j hj
    rw [U.mem_cell,(U.chain k).index_iff]
    rw [U.mem_cell,(U.chain l).index_iff] at hj
    exact U.mono le hj
  cover := by
    intro i j
    have e : (U.base.rep i)⁻¹ * U.base.rep j ∈ (⋃ k, ((U.chain k).H : Set G)) := by
      rw [U.cover]
      exact mem_univ _
    obtain ⟨k,hk⟩ := mem_iUnion.mp e
    exact ⟨k,(U.mem_cell i j k).mpr (((U.chain k).index_iff _ _).mpr hk)⟩

lemma box_site (x y : G) (k : ℕ) :
    y ∈ U.box x k ↔ U.base.index y ∈ U.nest.cell (U.base.index x) k := by
  change y ∈ range ((U.chain k).atPoint x) ↔ _ ∈ U.cell _ _
  rw [U.mem_cell,U.rep_index,U.rep_index,(U.chain k).inside_place]

lemma box_chart (x : G) (i : U.Site) (z : U.base.H) (k : ℕ) :
    U.base.place i z ∈ U.box x k ↔ i ∈ U.nest.cell (U.base.index x) k := by
  rw [U.box_site,U.base.index_at]

end Tower

end PoissonGroups
