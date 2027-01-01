module

public import Competitor
public import FixedSite

@[expose] public section

/-!
# The finite set of base cosets inside a parent

The volume ratio is exactly the cardinality of the finite index set.
Translating the parent to itself moves any given base coset to any
other. This will transfer a joint probability without assuming
independence between the event and the occupied sites.
-/

open MeasureTheory MeasurableSpace Set Filter Function TopologicalSpace IIDCloud
open UniversalPoisson.Codes FinitePoissonSplitting
open scoped ENNReal Pointwise

noncomputable section
namespace PoissonGroups

open Marked
namespace Tower

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (U : Tower G) (x : G) (k : ℕ)

abbrev Sites := ↥(U.nest.cell (U.base.index x) k)

instance : Nonempty (U.Sites x k) := ⟨⟨_,U.nest.self _ _⟩⟩

def row (X : Config G) (i : U.Sites x k) := U.base.unroll X i.val

def patch (i : U.Sites x k) := U.box (U.base.rep i.val) 0

lemma inside_patch (i : U.Sites x k) (y : G) :
    y ∈ U.patch x k i ↔ i.val = U.base.index y := by
  change y ∈ range (U.base.atPoint _) ↔ _
  rw [U.base.inside_place,U.base.index_rep]

omit [IsTopologicalGroup G] in
lemma base_sub : U.box x 0 ⊆ U.box x k := by
  intro y hy
  apply (U.chain k).inside_place.mpr
  exact U.class_of_base (U.base.inside_place.mp hy) k

lemma union_patches : U.box x k = ⋃ i : U.Sites x k, U.patch x k i := by
  ext y
  rw [U.box_site,mem_iUnion]
  constructor
  · exact fun hy => ⟨⟨_,hy⟩,(U.inside_patch x k _ _).mpr rfl⟩
  rintro ⟨i,h⟩
  rw [← (U.inside_patch _ _ i _).mp h]
  exact i.property

lemma disjoint_patches : Pairwise (Disjoint on U.patch x k) := by
  intro i j ne
  exact Set.disjoint_left.mpr fun y hi hj => ne (Subtype.ext
    (((U.inside_patch _ _ i y).mp hi).trans ((U.inside_patch _ _ j y).mp hj).symm))

lemma empty_site (X : Config G) (i : U.Sites x k) :
    U.row x k X i = ∅ ↔ X ∈ Config.miss (U.patch x k i) := by
  constructor
  · intro e z hz hy
    obtain ⟨u,rfl⟩ := hy
    have a : u ∈ (U.row x k X i).pts := (U.base.mem_read _ _ _).mpr hz
    simp [e] at a
  intro h
  ext z
  change z ∈ (U.base.read (U.base.rep i.val) X).pts ↔ _
  rw [U.base.mem_read]
  exact iff_of_false (fun hz => h _ hz ⟨z,rfl⟩) (by simp)

lemma translates_parent (i : U.Sites x k) (y : G) :
    (U.base.rep i.val * x⁻¹) * y ∈ U.box x k ↔ y ∈ U.box x k := by
  have e : (U.chain k).index x = (U.chain k).index (U.base.rep i.val) :=
    (U.chain k).inside_place.mp ((U.box_site x _ k).mpr
      (by rw [U.base.index_rep]; exact i.property))
  change _ ∈ range ((U.chain k).atPoint x) ↔ _ ∈ range ((U.chain k).atPoint x)
  rw [(U.chain k).inside_place,(U.chain k).inside_place]
  convert (U.chain k).translate_class (U.base.rep i.val * x⁻¹) x y using 2
  rw [mul_assoc,inv_mul_cancel,mul_one,e]

lemma translates_patch (i : U.Sites x k) (y : G) :
    (U.base.rep i.val * x⁻¹) * y ∈ U.patch x k i ↔ y ∈ U.box x 0 := by
  change _ ∈ range (U.base.atPoint _) ↔ _ ∈ range (U.base.atPoint _)
  rw [U.base.inside_place,U.base.inside_place]
  convert U.base.translate_class (U.base.rep i.val * x⁻¹) x y using 2
  rw [mul_assoc,inv_mul_cancel,mul_one]

variable [MeasurableSpace G] [BorelSpace G] [T2Space G] (η : Measure G) [η.IsHaarMeasure]

lemma volume_sites :
    η.real (U.box x k) = (Fintype.card (U.Sites x k) : ℝ) * η.real U.base.H := by
  have cp (i : U.Sites x k) : IsCompact (U.patch x k i) := U.compact_box _ _
  rw [U.union_patches,measureReal_iUnion_fintype (U.disjoint_patches x k)
    (fun i => (cp i).measurableSet) (fun i => (cp i).measure_lt_top.ne)]
  simp only [patch,measureReal_def,U.volume_box,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

variable [SecondCountableTopology G] [WeaklyLocallyCompactSpace G]
    {a : ℝ} {μ : Measure (Config G)}

lemma row_mp (hnd : ¬ DiscreteTopology G) (ha : 0 < a) (hm : Config.Poisson η a μ) :
    MeasurePreserving (U.row x k) μ
      (Measure.pi fun _ => process (U.base.normalized η) (a * η.real U.base.H)) := by
  have := U.base.standard
  have := U.base.probability η
  let κ := process (U.base.normalized η) (a * η.real U.base.H)
  have : IsProbabilityMeasure κ := process_probability _ (mul_pos ha (U.base.volume_pos η)).le
  exact (mp_restrict_iid κ
    (show Injective (Subtype.val : U.Sites x k → U.Site) from Subtype.val_injective)).comp
    (U.base.unroll_mp η hnd ha hm)

end Tower
end PoissonGroups
