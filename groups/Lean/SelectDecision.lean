module

public import OrbitPurification

@[expose] public section

/-!
# Reading arbitrary assignment-dependent outputs

Use one measurable response for each decision on the reordered tuple.
Outside the full-measure domain of injective tuples with a defined
decision, use a specified default.
-/

open MeasureTheory Set Filter Function IIDCloud EquivariantThinning.Cube

noncomputable section
namespace PoissonGroups

variable {S : Type*} [MeasurableSpace S] {n : ℕ} {ν : Measure S} {G : Set (S ≃ᵐ S)}

namespace Decision

variable {J Y : Type*} (D : Decision ν G n J)
  (V : J → Tuple S n → Y) (d : Tuple S n → Y)

def live : Set (Tuple S n) := {x | Injective x ∧ ∃ k π, x ∈ D.D k π}

lemma live_meas [Countable J] [MeasurableEq S] : MeasurableSet D.live := by
  simp only [live,ofPred_and,ofPred_exists]
  exact measurable_injective.inter (MeasurableSet.iUnion fun k =>
    MeasurableSet.iUnion fun π => D.meas k π)

lemma live_ae [MeasurableEq S] [IsProbabilityMeasure ν] [NullSingletonClass ν] :
    ∀ᵐ x ∂iid ν n, x ∈ D.live := by
  filter_upwards [ae_injective ν n,D.cover] with _ hx hy using ⟨hx,hy⟩

lemma live_perm (π : Perm n) (x : Tuple S n) : perm π x ∈ D.live ↔ x ∈ D.live := by
  constructor
  · rintro ⟨h,k,σ,hσ⟩
    have hx : Injective x := by simpa [perm,comp_def] using h.comp π.symm.injective
    exact ⟨hx,k,π*σ,(D.relabel _ _ _ _).mp hσ⟩
  · rintro ⟨h,k,σ,hσ⟩
    exact ⟨h.comp π.injective,k,π⁻¹ * σ,(D.relabel _ _ _ _).mpr (by simpa using hσ)⟩

lemma live_move (g : S ≃ᵐ S) (hg : g ∈ G) (x : Tuple S n) :
    g ∘ x ∈ D.live ↔ x ∈ D.live := by
  constructor
  · rintro ⟨h,k,π,hπ⟩
    exact ⟨Injective.of_comp h,k,π,(D.stable _ _ g hg _).mp hπ⟩
  · rintro ⟨h,k,π,hπ⟩
    exact ⟨g.injective.comp h,k,π,(D.stable _ _ g hg _).mpr hπ⟩

open scoped Classical in
def select (x : Tuple S n) : Y :=
  if h : x ∈ D.live then
    V h.2.choose (perm h.2.choose_spec.choose x)
  else d x

lemma select_on {x : Tuple S n} (hx : Injective x) {k : J} {π : Perm n}
    (h : x ∈ D.D k π) : D.select V d x = V k (perm π x) := by
  have h' : x ∈ D.live := ⟨hx,k,π,h⟩
  rw [select,dite_eq_left h']
  obtain ⟨e,e'⟩ := D.unique _ _ _ _ _ h'.2.choose_spec.choose_spec h
  rw [e',e]

lemma select_off {x : Tuple S n} (hx : x ∉ D.live) : D.select V d x = d x := by
  rw [select,dite_eq_right hx]

lemma select_meas [MeasurableEq S] [MeasurableSpace Y] [Countable J]
    (mv : ∀ j, Measurable (V j)) (md : Measurable d) :
    Measurable (D.select V d) := by
  intro U hu
  have eq : D.select V d ⁻¹' U =
      (D.liveᶜ ∩ d ⁻¹' U) ∪ ⋃ k, ⋃ π,
        ((D.live ∩ D.D k π) ∩ (fun x => V k (perm π x)) ⁻¹' U) := by
    ext x
    simp only [mem_union,mem_inter_iff,mem_compl_iff,mem_preimage,mem_iUnion]
    constructor
    · intro hx
      by_cases h : x ∈ D.live
      · obtain ⟨k,π,hk⟩ := h.2
        rw [D.select_on V d h.1 hk] at hx
        exact Or.inr ⟨k,π,⟨h,hk⟩,hx⟩
      exact Or.inl ⟨h,by rwa [D.select_off V d h] at hx⟩
    · rintro (⟨h,hx⟩|⟨k,π,⟨h,hk⟩,hx⟩)
      · rwa [D.select_off V d h]
      · rwa [D.select_on V d h.1 hk]
  rw [eq]
  refine (D.live_meas.compl.inter (md hu)).union (MeasurableSet.iUnion fun k =>
    MeasurableSet.iUnion fun π => (D.live_meas.inter (D.meas _ _)).inter ?_)
  exact ((mv k).comp (meas_perm π)) hu

lemma select_labels (hd : ∀ π x, d (perm π x) = d x) (π : Perm n) (x : Tuple S n) :
    D.select V d (perm π x) = D.select V d x := by
  by_cases hx : x ∈ D.live
  · obtain ⟨k,σ,hs⟩ := hx.2
    have h : perm π x ∈ D.D k (π⁻¹*σ) := (D.relabel _ _ _ _).mpr (by simpa using hs)
    rw [D.select_on V d ((D.live_perm π x).mpr hx).1 h,D.select_on V d hx.1 hs,
      perm_mul,mul_inv_cancel_left]
  rw [D.select_off V d (mt (D.live_perm π x).mp hx), D.select_off V d hx,hd]

lemma select_move (g : S ≃ᵐ S) (hg : g ∈ G) (moveY : Y → Y)
    (hd : ∀ x, d (g ∘ x) = moveY (d x))
    (hv : ∀ j x, V j (g ∘ x) = moveY (V j x)) (x : Tuple S n) :
    D.select V d (g ∘ x) = moveY (D.select V d x) := by
  by_cases hx : x ∈ D.live
  · obtain ⟨k,π,hk⟩ := hx.2
    have h : g ∘ x ∈ D.D k π := (D.stable _ _ g hg _).mpr hk
    rw [D.select_on V d ((D.live_move g hg x).mpr hx).1 h,D.select_on V d hx.1 hk]
    exact hv _ _
  rw [D.select_off V d (mt (D.live_move g hg x).mp hx),D.select_off V d hx,hd]

variable [Fintype J] [MeasurableEq S] [IsProbabilityMeasure ν] [NullSingletonClass ν]

lemma select_law {A : Set Y} (mv : ∀ j, MeasurableSet (V j ⁻¹' A)) :
    (iid ν n).real (D.select V d ⁻¹' A) =
      ∑ j, (Fintype.card (Perm n):ℝ) *
        ((iid ν n).restrict (D.D j 1)).real (V j ⁻¹' A) := by
  let E (j : J) := (V j ⁻¹' A) ∩ D.D j 1
  let U (p : J × Perm n) := (perm p.2) ⁻¹' E p.1
  have me (j) : MeasurableSet (E j) := (mv j).inter (D.meas _ _)
  have mm (p) : MeasurableSet (U p) := (me _).preimage (meas_perm _)
  have spec (p : J × Perm n) (x : Tuple S n) :
      x ∈ U p ↔ V p.1 (perm p.2 x) ∈ A ∧ x ∈ D.D p.1 p.2 := by
    simp only [U,E,mem_preimage,mem_inter_iff,D.relabel,mul_one]
  have sep : Pairwise (Disjoint on U) := by
    intro p q h
    refine Set.disjoint_left.mpr ?_
    intro x hp hq
    exact h (Prod.ext_iff.mpr (D.unique _ _ _ _ _ ((spec _ _).mp hp).2 ((spec _ _).mp hq).2))
  have eq : D.select V d ⁻¹' A =ᵐ[iid ν n] ⋃ p, U p := by
    filter_upwards [D.live_ae] with x hx
    rw [mem_preimage,mem_iUnion]
    constructor
    · intro h
      obtain ⟨j,π,hj⟩ := hx.2
      rw [D.select_on V d hx.1 hj] at h
      exact ⟨(j,π),(spec _ _).mpr ⟨h,hj⟩⟩
    rintro ⟨p,hp⟩
    obtain ⟨h,h'⟩ := (spec _ _).mp hp
    rwa [D.select_on V d hx.1 h']
  have q (j) (π : Perm n) : (iid ν n).real (U (j,π)) =
      ((iid ν n).restrict (D.D j 1)).real (V j ⁻¹' A) := by
    rw [measureReal_restrict_apply (mv _)]
    exact (mp_perm ν π).measureReal_preimage (me j).nullMeasurableSet
  rw [measureReal_congr eq,measureReal_iUnion_fintype sep mm,Fintype.sum_prod_type]
  simp only [q,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

end Decision
end PoissonGroups
