module

public import TorusFamily
public import CloudStandard

@[expose] public section

/-!
# Splitting and reassembling the labelled configuration
-/
open MeasureTheory Set Filter
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Tori
namespace Family
open Cube EquivariantThinning.Ordering IIDCloud

variable {I S : Type*} [Fintype I] [MeasurableSpace S]
variable (F : Family I S)

def parts (C : Cloud S) (i : I) : Cloud S := ⟨C.pts.filter fun x => F.label x = i⟩

def merge (x : I → Cloud S) : Cloud S :=
  ⟨Finset.univ.biUnion fun i => (F.parts (x i) i).pts⟩

lemma mem_parts (C : Cloud S) (i : I) (x : S) :
    x ∈ (F.parts C i).pts ↔ x ∈ C.pts ∧ F.label x = i := Finset.mem_filter

lemma mem_merge (C : I → Cloud S) (x : S) :
    x ∈ (F.merge C).pts ↔ x ∈ (C (F.label x)).pts := by
  simp [merge,F.mem_parts]

lemma merge_parts (C : Cloud S) : F.merge (F.parts C) = C := by
  ext x
  simp [F.mem_merge,F.mem_parts]

lemma count_parts (C : Cloud S) (i : I) (U : Set S) :
    count U (F.parts C i) = count ({x | F.label x = i} ∩ U) C := by
  simp [parts,count,Finset.filter_filter]

lemma count_merge (C : I → Cloud S) (U : Set S) :
    count U (F.merge C) = ∑ i, count U (F.parts (C i) i) := by
  simp only [merge,count,Finset.filter_biUnion]
  apply Finset.card_biUnion
  intro i _ j _ n
  refine Finset.disjoint_left.mpr ?_
  intro x h h'
  exact n (((F.mem_parts _ _ _).mp (Finset.mem_filter.mp h).1).2.symm.trans
    ((F.mem_parts _ _ _).mp (Finset.mem_filter.mp h').1).2)

lemma parts_meas : Measurable F.parts := by
  refine Measurable.of_eval fun i => measurable_comap_iff.mpr (Measurable.of_eval ?_)
  rintro ⟨U,hU⟩
  change Measurable fun C => count U (F.parts C i)
  simp only [F.count_parts]
  exact measurable_count ((F.fibre i).inter hU)

lemma merge_meas : Measurable F.merge := by
  refine measurable_comap_iff.mpr (Measurable.of_eval ?_)
  rintro ⟨U,hU⟩
  change Measurable fun C => count U (F.merge C)
  simp only [F.count_merge,F.count_parts]
  exact Finset.measurable_sum _ fun i _ =>
    (measurable_count ((F.fibre i).inter hU)).comp (measurable_pi_apply i)

lemma parts_move {g : S ≃ᵐ S} (h : g ∈ F.G) (C : Cloud S) (i : I) :
    F.parts (C.move g) i = (F.parts C i).move g := by
  ext x
  obtain ⟨x,rfl⟩ := g.surjective x
  simp [F.mem_parts,Cloud.move,F.stable g h]

lemma merge_move {g : S ≃ᵐ S} (h : g ∈ F.G) (C : I → Cloud S) :
    F.merge (fun i => (C i).move g) = (F.merge C).move g := by
  ext x
  obtain ⟨x,rfl⟩ := g.surjective x
  simp [F.mem_merge,Cloud.move,F.stable g h]

lemma merge_sub {C : Cloud S} {Y : I → Cloud S} (h : ∀ i, Y i ⊆ F.parts C i) :
    F.merge Y ⊆ C := by
  intro x p
  exact ((F.mem_parts C _ x).mp (h _ ((F.mem_merge _ x).mp p))).1

end Family
end Tori
end EquivariantThinning
