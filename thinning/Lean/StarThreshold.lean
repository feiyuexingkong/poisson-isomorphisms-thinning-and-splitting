module

public import LabelledCircles

@[expose] public section

/-!
# The partition criterion and the exact error formula
-/
open MeasureTheory Set Filter IIDCloud
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Tori
open TV Counts

namespace StarData

variable {K : Type*} [Fintype K] (D : StarData K)

def L := min ((1-D.a)/2) (1-2*D.a)

def Splits := ∃ U : Finset K, (∑ j ∈ U, D.b j) ≤ D.L ∧ (∑ j ∈ Uᶜ, D.b j) ≤ D.L

lemma compl (U : Finset K) : ∑ j ∈ Uᶜ, D.b j = D.B - ∑ j ∈ U, D.b j := by
  rw [eq_sub_iff_add_eq,add_comm,Finset.sum_add_sum_compl]
  rfl

lemma image_eq {X : Finset (Idx K)} (h : X ⊆ D.graph.leaves) :
    ∃ U : Finset K, U.image leaf = X := by
  rw [D.leaves] at h
  refine ⟨Finset.univ.filter fun i => leaf i ∈ X,?_⟩
  ext x
  constructor
  · intro p
    obtain ⟨j,q,rfl⟩ := Finset.mem_image.mp p
    exact (Finset.mem_filter.mp q).2
  · intro p
    obtain ⟨j,q,rfl⟩ := Finset.mem_image.mp (h p)
    exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨q,p⟩,rfl⟩

lemma partition : D.graph.Partition ↔ D.Splits := by
  constructor
  · rintro ⟨X,h,p⟩
    obtain ⟨U,rfl⟩ := D.image_eq h
    rw [D.leaf_mass,D.b_eq] at p
    exact ⟨U,p.1,by rw [D.compl]; exact p.2⟩
  · rintro ⟨U,x,y⟩
    refine ⟨U.image leaf,?_,?_⟩
    · rw [D.leaves]
      exact Finset.image_mono leaf (Finset.subset_univ _)
    rw [D.leaf_mass,D.b_eq,← D.compl]
    exact ⟨x,y⟩

theorem star_error :
    IsLeast {v | ∃ U : Finset K, D.graph.priceAt (∑ j ∈ U, D.b j) = v}
      (pairBest D.model.law D.model.G 1) := by
  obtain ⟨⟨X,h,q⟩,z⟩ := D.graph.optimum
  obtain ⟨V,rfl⟩ := D.image_eq h
  rw [D.leaf_mass] at q
  refine ⟨⟨_,q⟩,?_⟩
  rintro _ ⟨U,rfl⟩
  exact z ⟨U.image leaf,by rw [D.leaves]; exact Finset.image_mono leaf (Finset.subset_univ _),
    by rw [D.leaf_mass]⟩

theorem star [Nonempty K] (c : 1/3 ≤ D.c) :
    (Universal D.model.law D.model.G ↔ D.model.AllCounts) ∧
    (D.model.AllCounts ↔ ExactPair D.model.law D.model.G 1) ∧
    (ExactPair D.model.law D.model.G 1 ↔ D.model.FullTest) ∧
    (D.model.FullTest ↔ D.Splits) := by
  obtain ⟨p,q,r,t⟩ := D.graph.bridge D.arcs (by rw [D.b_eq]; exact D.b_pos)
    (by rwa [D.c_eq])
  exact ⟨p,q,r,t.trans D.partition⟩

theorem universal_iff [Nonempty K] (c : 1/3 ≤ D.c) :
    Universal D.model.law D.model.G ↔ D.Splits := by
  obtain ⟨p,q,r,s⟩ := D.star c
  exact p.trans (q.trans (r.trans s))

end StarData
end Tori
end EquivariantThinning
