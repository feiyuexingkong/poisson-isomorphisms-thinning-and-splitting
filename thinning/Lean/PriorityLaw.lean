module

public import PriorityOrder

@[expose] public section

/-!
# The winning point has the normalized exterior law

On each membership pattern the selected coordinate is fixed. Its
conditional distribution is independent of the other coordinates.
-/
open MeasureTheory Set Filter IIDCloud
noncomputable section
namespace EquivariantThinning
namespace Ordering
open Pair Cube TV

variable {S : Type*} [MeasurableSpace S] {n : ℕ}
variable {ν : Measure S} [IsProbabilityMeasure ν] {G : Set (S ≃ᵐ S)} {K : Set S}
variable {B : Set (Cloud S)} {t : ℝ}

def inside (K : Set S) (n : ℕ) : Set (Fin n → S) := {x | ∀ i, x i ∈ K}

lemma inside_meas (m : MeasurableSet K) (n : ℕ) : MeasurableSet (inside K n) := by
  have e : inside K n = ⋂ i, (fun x : Fin n → S => x i) ⁻¹' K := by ext; simp [inside]
  rw [e]
  exact MeasurableSet.iInter fun i => m.preimage (measurable_pi_apply _)

lemma pi_real (ν : Measure S) [IsProbabilityMeasure ν] (A : Fin n → Set S) :
    (iid ν n).real (univ.pi A) = ∏ i, ν.real (A i) := by
  rw [measureReal_def,iid,Measure.pi_pi,ENNReal.toReal_prod]
  rfl

lemma inside_real (ν : Measure S) [IsProbabilityMeasure ν] (K : Set S) (n : ℕ) :
    (iid ν n).real (inside K n) = ν.real K ^ n := by
  have e : inside K n = univ.pi (fun _ : Fin n => K) := by ext; simp [inside]
  rw [e,pi_real]
  simp

def maskSet (K : Set S) (q : Mask n) (i : Fin n) : Set S :=
  if q i = true then K else Kᶜ

omit [MeasurableSpace S] in
lemma band_eq (K : Set S) (q : Mask n) : band K q = univ.pi (maskSet K q) := by
  ext x
  simp only [band,mem_ofPred_eq,Set.mem_pi,mem_univ,forall_true_left]
  refine forall_congr' fun i => ?_
  cases h : q i <;> simp [maskSet,h]

lemma coordinate_ratio (ν : Measure S) [IsProbabilityMeasure ν]
    (A : Fin n → Set S) (i : Fin n) (E : Set S) :
    (iid ν n).real (univ.pi A ∩ {x | x i ∈ E}) * ν.real (A i) =
      (iid ν n).real (univ.pi A) * ν.real (A i ∩ E) := by
  let C := Function.update A i (A i ∩ E)
  have e : univ.pi A ∩ {x | x i ∈ E} = univ.pi C := by
    ext x
    constructor
    · rintro ⟨h,l⟩ j _
      by_cases eq : j = i
      · subst j
        rw [show C i = A i ∩ E by simp [C]]
        exact ⟨h _ (mem_univ _),l⟩
      · simpa only [C,Function.update_of_ne eq] using h j (mem_univ _)
    · intro h
      have hi : x i ∈ A i ∩ E := by simpa [C] using h i (mem_univ _)
      refine ⟨fun j _ => ?_,hi.2⟩
      by_cases eq : j = i
      · subst j
        exact hi.1
      · simpa only [C,Function.update_of_ne eq] using h j (mem_univ _)
  rw [e,pi_real,pi_real,← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun j => ν.real (A j)) (Finset.mem_univ i)]
  have eq : (∏ j ∈ Finset.univ.erase i, ν.real (C j)) =
      ∏ j ∈ Finset.univ.erase i, ν.real (A j) :=
    Finset.prod_congr rfl fun j hj => by rw [show C j = A j from
      Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _]
  rw [eq,show C i = A i ∩ E by simp [C]]
  ring

def exterior (ν : Measure S) (K : Set S) (B : Set (Cloud S)) :=
  ν.real (Kᶜ ∩ single ⁻¹' B) / ν.real Kᶜ

lemma band_vote (ν : Measure S) [IsProbabilityMeasure ν]
    (hp : 0 < ν.real Kᶜ) (q : Mask n) (no : (∅ : Cloud S) ∉ B) :
    (iid ν n).real (band K q ∩ vote q ⁻¹' B) =
      (iid ν n).real (band K q ∩ (inside K n)ᶜ) * exterior ν K B := by
  by_cases h : Eligible q
  · have he : q h.choose = false := h.choose_spec
    have sub : band K q ⊆ (inside K n)ᶜ :=
      fun x hx k => Bool.false_ne_true (he.symm.trans ((hx _).mp (k _)))
    have a := coordinate_ratio ν (maskSet K q) h.choose (single ⁻¹' B)
    rw [show maskSet K q h.choose = Kᶜ by simp [maskSet,he]] at a
    have e : vote q ⁻¹' B = {x : Fin n → S | x h.choose ∈ single ⁻¹' B} := by
      ext
      simp [vote,h]
    rw [inter_eq_left.mpr sub,e,band_eq,exterior,← mul_div_assoc,eq_div_iff hp.ne']
    exact a
  · have sub : band K q ⊆ inside K n := by
      intro x hx i
      exact (hx i).mpr (Bool.eq_true_of_not_eq_false fun a => h ⟨i,a⟩)
    have e : band K q ∩ (inside K n)ᶜ = ∅ :=
      eq_empty_of_forall_notMem fun _ hx => hx.2 (sub hx.1)
    have empty : vote q ⁻¹' B = ∅ := by ext; simp [vote,h,no]
    simp [e,empty,Measure.real]

variable [StandardBorelSpace S]

lemma priority_law (ν : Measure S) [IsProbabilityMeasure ν] (m : MeasurableSet K)
    (hp : 0 < ν.real Kᶜ) (mb : MeasurableSet B) (no : (∅ : Cloud S) ∉ B) :
    mass ν (priority (n := n) K) B = (1 - ν.real K ^ n) * exterior ν K B := by
  let A := (inside K n)ᶜ
  have eq : (⋃ q, band K q ∩ A) = A := by
    ext x
    obtain ⟨q,hq⟩ := band_full K x
    exact ⟨fun h => (mem_iUnion.mp h).elim fun _ hl => hl.2,
      fun h => mem_iUnion.mpr ⟨q,hq,h⟩⟩
  have d : Pairwise (Function.onFun Disjoint (fun q => band K q ∩ A)) :=
    fun i j ne => disjoint_left.mpr fun x hi hj => ne (band_unique K x i j hi.1 hj.1)
  have a : (iid ν n).real A = 1 - ν.real K ^ n := by
    rw [measureReal_compl (inside_meas m n),inside_real]
    simp [Measure.real]
  rw [priority,patch_noempty (band_unique K) (band_meas m) vote_meas mb no,← a,← eq,
    measureReal_iUnion_fintype d (fun q => (band_meas m q).inter (inside_meas m n).compl),
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun q _ => band_vote ν hp q no

theorem eligible_row [NullSingletonClass ν] (hG : ∀ g ∈ G, MeasurePreserving g ν ν)
    (hd : PairStatistic ν G) (k : InvariantSet G K) (hp : 0 < ν.real Kᶜ) (hn : 3 ≤ n)
    (a : 0 ≤ t) (b : t ≤ 1) :
    ∃ f : LabelRule S n, Row G f ∧ ∀ B, MeasurableSet B → (∅ : Cloud S) ∉ B →
      mass ν f B = t * (1 - ν.real K ^ n) * exterior ν K B := by
  have h : Nontrivial (Fin n) := by
    rw [← Fintype.one_lt_card_iff_nontrivial,Fintype.card_fin]
    omega
  obtain ⟨F,hf⟩ := domain_of_pair hn hd
  obtain ⟨r,mr,dr,_,ir⟩ := hd
  obtain ⟨u,hu⟩ := marked_exists hf k (cuts_of_pair hG mr dr ir)
  refine ⟨_,serveK_row hf k hu b,fun B mb no => ?_⟩
  rw [serveK_law hf k hu a b mb no,priority_law ν k.meas hp mb no,mul_assoc]

end Ordering
end EquivariantThinning
