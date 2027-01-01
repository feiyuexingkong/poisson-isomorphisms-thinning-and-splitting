module

public import IIDCloud

@[expose] public section

/-!
# Gluing a countable family of disjoint measurable decisions
-/
open MeasureTheory Set
noncomputable section
namespace IIDCloud

variable {J X Y : Type*} {A : J → Set X} {f : J → X → Y} {d : Y}

def UniqueCell (A : J → Set X) := ∀ x i j, x ∈ A i → x ∈ A j → i = j

open scoped Classical in
def patch (A : J → Set X) (f : J → X → Y) (d : Y) (x : X) :=
  if h : ∃ j, x ∈ A j then f h.choose x else d

lemma patch_on (hu : UniqueCell A) (f : J → X → Y) (d : Y)
    {x : X} {j : J} (hx : x ∈ A j) : patch A f d x = f j x := by
  have e : ∃ i, x ∈ A i := ⟨j,hx⟩
  rw [patch,dite_eq_left e]
  exact congrArg (fun i => f i x) (hu _ _ _ e.choose_spec hx)

lemma patch_off (f : J → X → Y) (d : Y) {x : X} (hx : ¬∃ i, x ∈ A i) :
    patch A f d x = d := by simp [patch,hx]

lemma UniqueCell.disjoint (hu : UniqueCell A) :
    Pairwise (Function.onFun Disjoint A) :=
  fun _ _ h => disjoint_left.mpr fun x hi hj => h (hu x _ _ hi hj)

lemma patch_preimage (hu : UniqueCell A) (f : J → X → Y) (d : Y) (B : Set Y) :
    patch A f d ⁻¹' B =
      (⋃ j, A j ∩ (f j ⁻¹' B)) ∪ ((⋃ j, A j)ᶜ ∩ ((fun _ => d) ⁻¹' B)) := by
  ext x
  by_cases h : ∃ j, x ∈ A j
  · obtain ⟨j,hj⟩ := h
    simp only [mem_preimage,patch_on hu f d hj,mem_union,mem_iUnion,mem_inter_iff,mem_compl_iff]
    refine ⟨fun e => Or.inl ⟨j,hj,e⟩,?_⟩
    rintro (⟨i,hi,he⟩|⟨h,_⟩)
    · rwa [hu x i j hi hj] at he
    · exact (h ⟨j,hj⟩).elim
  · have e (j : J) : x ∉ A j := fun hj => h ⟨j,hj⟩
    simp [patch_off f d h,e]

variable [MeasurableSpace X] [Countable J] [MeasurableSpace Y]

lemma patch_meas (hu : UniqueCell A) (ma : ∀ i, MeasurableSet (A i))
    (mf : ∀ i, Measurable (f i)) (d : Y) : Measurable (patch A f d) := by
  intro B mb
  rw [patch_preimage hu]
  exact (MeasurableSet.iUnion fun j => (ma j).inter (mb.preimage (mf j))).union
    ((MeasurableSet.iUnion ma).compl.inter (mb.preimage measurable_const))

omit [Countable J] in
lemma patch_real [Fintype J] {μ : Measure X} [IsProbabilityMeasure μ]
    (hu : UniqueCell A) (ma : ∀ i, MeasurableSet (A i))
    (mf : ∀ i, Measurable (f i)) (d : Y) (full : ∀ᵐ x ∂μ, ∃ i, x ∈ A i)
    {B : Set Y} (mb : MeasurableSet B) :
    μ.real (patch A f d ⁻¹' B) = ∑ i, μ.real (A i ∩ f i ⁻¹' B) := by
  have e : patch A f d ⁻¹' B =ᵐ[μ] ⋃ i, A i ∩ (f i ⁻¹' B) := by
    filter_upwards [full] with x hx
    rw [patch_preimage hu]
    simp [hx]
  have dp : Pairwise (Function.onFun Disjoint (fun i => A i ∩ (f i ⁻¹' B))) :=
    fun _ _ ne => (hu.disjoint ne).mono inter_subset_left inter_subset_left
  rw [measureReal_congr e,measureReal_iUnion_fintype dp
    (fun i => (ma i).inter (mb.preimage (mf i)))]

end IIDCloud
