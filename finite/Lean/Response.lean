module

public import Ports

@[expose] public section

/-!
# Reading a decision on unordered configurations

The two choices act on the original positions. Outside the conull set
the default is to give every point to the first side. Collision tuples
give two empty configurations. Both relabeling and equivariance hold
pointwise.
-/

open MeasureTheory Set Filter Function IIDCloud EquivariantThinning.Cube

noncomputable section
namespace PoissonGroups

variable {S : Type*} [MeasurableSpace S] {n : ℕ} {ν : Measure S} {G : Set (S ≃ᵐ S)}

namespace Decision

variable (D : Decision ν G n (Slot n)) (L : Side n) (d : LabelRule S n)

def good : Set (Tuple S n) := {x | Injective x ∧ ∃ k π, x ∈ D.D k π}

lemma good_meas [MeasurableEq S] : MeasurableSet D.good := by
  simp only [good,ofPred_and,ofPred_exists]
  exact measurable_injective.inter (MeasurableSet.iUnion fun k =>
    MeasurableSet.iUnion fun π => D.meas k π)

lemma good_ae [MeasurableEq S] [IsProbabilityMeasure ν] [NullSingletonClass ν] :
    ∀ᵐ x ∂iid ν n, x ∈ D.good := by
  filter_upwards [ae_injective ν n,D.cover] with _ hx hy using ⟨hx,hy⟩

lemma good_perm (π : Perm n) (x : Tuple S n) : perm π x ∈ D.good ↔ x ∈ D.good := by
  constructor
  · rintro ⟨h,k,σ,hσ⟩
    have hx : Injective x := by simpa [perm,comp_def] using h.comp π.symm.injective
    exact ⟨hx,k,π*σ,(D.relabel _ _ _ _).mp hσ⟩
  · rintro ⟨h,k,σ,hσ⟩
    exact ⟨h.comp π.injective,k,π⁻¹ * σ,(D.relabel _ _ _ _).mpr (by simpa using hσ)⟩

lemma good_move (g : S ≃ᵐ S) (hg : g ∈ G) (x : Tuple S n) :
    g ∘ x ∈ D.good ↔ x ∈ D.good := by
  constructor
  · rintro ⟨h,k,π,hπ⟩
    exact ⟨Injective.of_comp h,k,π,(D.stable _ _ g hg _).mp hπ⟩
  · rintro ⟨h,k,π,hπ⟩
    exact ⟨g.injective.comp h,k,π,(D.stable _ _ g hg _).mpr hπ⟩

open scoped Classical in
def respond (x : Tuple S n) : Cloud S :=
  if h : x ∈ D.good then
    sample (perm h.2.choose_spec.choose x ∘ L.port h.2.choose)
  else d x

lemma respond_on {x : Tuple S n} (hx : Injective x) {k : Slot n} {π : Perm n}
    (h : x ∈ D.D k π) : D.respond L d x = sample (perm π x ∘ L.port k) := by
  have h' : x ∈ D.good := ⟨hx,k,π,h⟩
  rw [respond,dite_eq_left h']
  obtain ⟨e,e'⟩ := D.unique _ _ _ _ _ h'.2.choose_spec.choose_spec h
  rw [e',e]

lemma respond_off {x : Tuple S n} (hx : x ∉ D.good) : D.respond L d x = d x := by
  rw [respond,dite_eq_right hx]

lemma respond_meas [MeasurableEq S] (md : Measurable d) :
    Measurable (D.respond L d) := by
  intro U hu
  have eq : D.respond L d ⁻¹' U =
      (D.goodᶜ ∩ d ⁻¹' U) ∪ ⋃ k, ⋃ π,
        ((D.good ∩ D.D k π) ∩ (fun x => sample (perm π x ∘ L.port k)) ⁻¹' U) := by
    ext x
    simp only [mem_union,mem_inter_iff,mem_compl_iff,mem_preimage,mem_iUnion]
    constructor
    · intro hx
      by_cases h : x ∈ D.good
      · obtain ⟨k,π,hk⟩ := h.2
        rw [D.respond_on L d h.1 hk] at hx
        exact Or.inr ⟨k,π,⟨h,hk⟩,hx⟩
      exact Or.inl ⟨h,by rwa [D.respond_off L d h] at hx⟩
    · rintro (⟨h,hx⟩|⟨k,π,⟨h,hk⟩,hx⟩)
      · rwa [D.respond_off L d h]
      · rwa [D.respond_on L d h.1 hk]
  rw [eq]
  refine (D.good_meas.compl.inter (md hu)).union (MeasurableSet.iUnion fun k =>
    MeasurableSet.iUnion fun π => (D.good_meas.inter (D.meas _ _)).inter ?_)
  exact (measurable_sample.comp ((proj_meas _).comp (meas_perm π))) hu

lemma respond_row [MeasurableEq S] (hd : Row G d) : Row G (D.respond L d) where
  meas := D.respond_meas L d hd.meas
  sub := by
    intro x
    by_cases hx : x ∈ D.good
    · obtain ⟨k,π,hk⟩ := hx.2
      rw [D.respond_on L d hx.1 hk]
      intro z hz
      have inj : Injective (perm π x ∘ L.port k) :=
        (hx.1.comp π.injective).comp (L.port k).injective
      obtain ⟨i,rfl⟩ := (mem_sample inj).mp hz
      exact (mem_sample hx.1).mpr ⟨_,rfl⟩
    rw [D.respond_off L d hx]
    exact hd.sub _
  labels := by
    intro π x
    by_cases hx : x ∈ D.good
    · obtain ⟨k,σ,hs⟩ := hx.2
      have h : perm π x ∈ D.D k (π⁻¹*σ) := (D.relabel _ _ _ _).mpr (by simpa using hs)
      rw [D.respond_on L d ((D.good_perm π x).mpr hx).1 h,D.respond_on L d hx.1 hs,
        perm_mul,mul_inv_cancel_left]
    rw [D.respond_off L d (mt (D.good_perm π x).mp hx), D.respond_off L d hx,hd.labels]
  equiv := by
    intro g hg x
    by_cases hx : x ∈ D.good
    · obtain ⟨k,π,hk⟩ := hx.2
      have h : g ∘ x ∈ D.D k π := (D.stable _ _ g hg _).mpr hk
      rw [D.respond_on L d ((D.good_move g hg x).mpr hx).1 h,D.respond_on L d hx.1 hk]
      exact move_sample _ _
    rw [D.respond_off L d (mt (D.good_move g hg x).mp hx), D.respond_off L d hx,hd.equiv g hg]

theorem respond_pair {L R : Side n} (H : Partners L R) (x : Tuple S n) :
    Allocated (sample x) (D.respond L sample x) (D.respond R (fun _ => ∅) x) := by
  by_cases hx : x ∈ D.good
  · obtain ⟨k,π,hk⟩ := hx.2
    rw [D.respond_on L _ hx.1 hk,D.respond_on R _ hx.1 hk]
    have inj : Injective (perm π x) := hx.1.comp π.injective
    simpa only [sample_perm] using ports_allocate H k inj
  rw [D.respond_off _ _ hx,D.respond_off _ _ hx]
  exact Allocated.keep _

end Decision
end PoissonGroups
