module

public import PatternOrder
public import PairProfile

@[expose] public section

/-!
# Selecting an eligible point from a larger sample

For each pattern choose one of its eligible indices. After the
conditional ordering this labelled operation is independent of the
original labels and has the same distribution as on an iid tuple.
-/
open MeasureTheory Set Filter IIDCloud
noncomputable section
namespace EquivariantThinning
namespace Ordering
open Pair Cube TV

variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] {n : ℕ}
variable {ν : Measure S} [IsProbabilityMeasure ν] {G : Set (S ≃ᵐ S)} {K : Set S}
variable {F : Set (Fin n → S)} {u : (Fin n → S) → ℝ} {t : ℝ} {B : Set (Cloud S)}

def Eligible (q : Mask n) := ∃ i, q i = false

open scoped Classical in
def vote (q : Mask n) (x : Fin n → S) : Cloud S :=
  if h : Eligible q then single (x h.choose) else ∅

omit [MeasurableSpace S] [StandardBorelSpace S] in
lemma vote_sub (q : Mask n) (x : Fin n → S) (hi : Function.Injective x) :
    vote q x ⊆ sample x := by
  unfold vote
  split
  · rename_i h
    exact Finset.singleton_subset_iff.mpr ((mem_sample hi).mpr ⟨h.choose,rfl⟩)
  · exact empty_subset _

omit [StandardBorelSpace S] in
lemma vote_equiv (q : Mask n) (g : S ≃ᵐ S) (x : Fin n → S) :
    vote q (g ∘ x) = (vote q x).move g := by
  unfold vote
  split
  · exact (move_single _ _).symm
  · exact (move_empty _).symm

lemma vote_meas (q : Mask n) : Measurable (vote (S := S) q) := by
  by_cases h : Eligible q
  · have e : vote (S := S) q = fun x => single (x h.choose) :=
      funext fun _ => dite_eq_left h
    rw [e]
    exact measurable_single.comp (measurable_pi_apply _)
  · have e : vote (S := S) q = fun _ => ∅ := funext fun _ => dite_eq_right h
    rw [e]
    exact measurable_const

omit [MeasurableSpace S] [StandardBorelSpace S] in
lemma vote_blind [Nontrivial (Fin n)] (q : Mask n) (B : Set (Cloud S)) :
    ∃ i, Blind i (vote q ⁻¹' B) := by
  by_cases h : Eligible q
  · obtain ⟨i,hi⟩ := exists_ne h.choose
    refine ⟨i,fun x y same => ?_⟩
    simp only [mem_preimage,vote,dite_eq_left h,same _ hi.symm]
  · obtain ⟨i⟩ := (inferInstance : Nonempty (Fin n))
    exact ⟨i,fun x y _ => by simp [vote,h]⟩

def priority (K : Set S) : LabelRule S n := patch (band K) vote ∅

lemma priority_meas (m : MeasurableSet K) :
    Measurable (priority (n := n) K) :=
  patch_meas (band_unique K) (band_meas m) vote_meas _

omit [MeasurableSpace S] [StandardBorelSpace S] in
lemma priority_sub (K : Set S) (x : Fin n → S) (hi : Function.Injective x) :
    priority K x ⊆ sample x := by
  obtain ⟨q,hq⟩ := band_full K x
  rw [priority,patch_on (band_unique K) _ _ hq]
  exact vote_sub _ _ hi

omit [StandardBorelSpace S] in
lemma priority_equiv (k : InvariantSet G K) (g : S ≃ᵐ S) (hg : g ∈ G)
    (x : Fin n → S) : priority K (g ∘ x) = (priority K x).move g := by
  obtain ⟨q,hq⟩ := band_full K x
  have a : g ∘ x ∈ band K q := (band_stable k q g hg x).mpr hq
  rw [priority,patch_on (band_unique K) _ _ a,patch_on (band_unique K) _ _ hq,vote_equiv]

def serveK (F : Set (Fin n → S)) (u : (Fin n → S) → ℝ) (t : ℝ) (K : Set S) :
    LabelRule S n := patch (fun ρ => stripe F u ρ t) (fun ρ => priority K ∘ perm ρ) ∅

omit [StandardBorelSpace S] [IsProbabilityMeasure ν] in
lemma stripe_unique_le (hf : Domain ν G F) (b : t ≤ 1) :
    UniqueCell (fun ρ => stripe F u ρ t) := by
  have sub (ρ : P n) : stripe F u ρ t ⊆ stripe F u ρ 1 :=
    iUnion_mono fun _ => tile_sub b
  exact fun x i j a c => stripe_unique hf x i j (sub i a) (sub j c)

omit [IsProbabilityMeasure ν] in
lemma serveK_row (hf : Domain ν G F) (k : InvariantSet G K)
    (uf : Marked ν G F K u) (b : t ≤ 1) :
    Row G (serveK F u t K) := by
  have un := stripe_unique_le (u := u) hf b
  refine ⟨patch_meas un (fun ρ => stripe_meas hf.meas uf.meas ρ t)
    (fun ρ => (priority_meas k.meas).comp (meas_perm ρ)) _,?_,?_,?_⟩
  · intro x
    by_cases h : ∃ ρ, x ∈ stripe F u ρ t
    · obtain ⟨ρ,hρ⟩ := h
      rw [serveK,patch_on un _ _ hρ]
      obtain ⟨π,hπ⟩ := mem_iUnion.mp hρ
      have inj := hf.simple _ hπ.2
      have hi : Function.Injective x := by
        simpa only [perm,Function.comp_def,Equiv.apply_symm_apply] using inj.comp π.symm.injective
      have sub := priority_sub K (perm ρ x) (hi.comp ρ.injective)
      rw [sample_perm] at sub
      exact sub
    · rw [serveK,patch_off _ _ h]
      exact empty_subset _
  · intro κ x
    by_cases h : ∃ ρ, perm κ x ∈ stripe F u ρ t
    · obtain ⟨ρ,hρ⟩ := h
      have a := (stripe_relabel κ ρ x).mp hρ
      rw [serveK,patch_on un _ _ hρ,patch_on un _ _ a]
      rfl
    · have a : ¬∃ ρ, x ∈ stripe F u ρ t := by
        rintro ⟨ρ,hρ⟩
        refine h ⟨κ⁻¹ * ρ,(stripe_relabel κ _ _).mpr ?_⟩
        rwa [mul_inv_cancel_left]
      rw [serveK,patch_off _ _ h,patch_off _ _ a]
  · intro g hg x
    by_cases h : ∃ ρ, x ∈ stripe F u ρ t
    · obtain ⟨ρ,hρ⟩ := h
      have a : g ∘ x ∈ stripe F u ρ t := (stripe_stable hf uf.stable ρ t g hg x).mpr hρ
      rw [serveK,patch_on un _ _ a,patch_on un _ _ hρ]
      exact priority_equiv k g hg _
    · have a : ¬∃ ρ, g ∘ x ∈ stripe F u ρ t := by
        rintro ⟨ρ,hρ⟩
        exact h ⟨ρ,(stripe_stable hf uf.stable ρ t g hg x).mp hρ⟩
      rw [serveK,patch_off _ _ a,patch_off _ _ h,move_empty]

omit [StandardBorelSpace S] in
lemma patch_noempty {I : Type*} [Fintype I] {A : I → Set (Fin n → S)}
    {f : I → LabelRule S n} (un : UniqueCell A) (ma : ∀ i, MeasurableSet (A i))
    (mf : ∀ i, Measurable (f i)) (m : MeasurableSet B) (no : (∅ : Cloud S) ∉ B) :
    mass ν (patch A f ∅) B = ∑ i, (iid ν n).real (A i ∩ f i ⁻¹' B) := by
  have d : Pairwise (Function.onFun Disjoint (fun i => A i ∩ f i ⁻¹' B)) :=
    fun _ _ ne => disjoint_left.mpr fun x a b => ne (un x _ _ a.1 b.1)
  have e : ((fun _ : Fin n → S => (∅ : Cloud S)) ⁻¹' B) = ∅ := by ext; simp [no]
  rw [TV.mass,patch_preimage un,e,inter_empty,union_empty,
    measureReal_iUnion_fintype d (fun i => (ma i).inter (m.preimage (mf i)))]

lemma serveK_law [Nontrivial (Fin n)] (hf : Domain ν G F) (k : InvariantSet G K)
    (uf : Marked ν G F K u) (a : 0 ≤ t) (b : t ≤ 1) (m : MeasurableSet B)
    (no : (∅ : Cloud S) ∉ B) :
    mass ν (serveK F u t K) B = t * mass ν (priority (n := n) K) B := by
  have un := stripe_unique_le (u := u) hf b
  have law (ρ : P n) :
      (iid ν n).real (stripe F u ρ t ∩ (priority K ∘ perm ρ) ⁻¹' B) =
        (t / size n) * mass ν (priority (n := n) K) B := by
    let A (q : Mask n) := band K q ∩ vote q ⁻¹' B
    have ma (q) : MeasurableSet (A q) :=
      (band_meas k.meas q).inter (m.preimage (vote_meas q))
    have eq : (priority K ∘ perm ρ) ⁻¹' B = ⋃ q, perm ρ ⁻¹' A q := by
      ext x
      obtain ⟨q,hq⟩ := band_full K (perm ρ x)
      rw [mem_preimage,Function.comp_apply,priority,patch_on (band_unique K) _ _ hq,mem_iUnion]
      refine ⟨fun h => ⟨q,hq,h⟩,?_⟩
      rintro ⟨j,hj⟩
      rw [band_unique K _ q j hq hj.1]
      exact hj.2
    have d : Pairwise (Function.onFun Disjoint
        (fun q => stripe F u ρ t ∩ perm ρ ⁻¹' A q)) :=
      fun i j ne => disjoint_left.mpr fun x h l => ne (band_unique K _ i j h.2.1 l.2.1)
    rw [eq,inter_iUnion,measureReal_iUnion_fintype d (fun q =>
      (stripe_meas hf.meas uf.meas ρ t).inter ((ma q).preimage (meas_perm ρ))),
      priority,patch_noempty (band_unique K) (band_meas k.meas) vote_meas m no,Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    have e : perm ρ ⁻¹' band K q = band K (q ∘ ρ.symm) := by
      have h := band_perm (K := K) ρ (q ∘ ρ.symm)
      have a : (q ∘ ρ.symm) ∘ ρ = q := funext fun i => congrArg q (ρ.symm_apply_apply i)
      rw [a] at h
      exact h
    obtain ⟨i,hi⟩ := vote_blind q B
    rw [← (mp_perm ν ρ).measureReal_preimage (ma q).nullMeasurableSet]
    unfold A
    rw [preimage_inter,e]
    exact marked_fraction hf k uf ρ a b _
      ((m.preimage (vote_meas q)).preimage (meas_perm ρ)) ⟨_,blind_perm ρ hi⟩
  rw [serveK,patch_noempty un (fun ρ => stripe_meas hf.meas uf.meas ρ t)
    (fun ρ => (priority_meas k.meas).comp (meas_perm ρ)) m no]
  simp only [law,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  change size n * _ = _
  rw [← mul_assoc,mul_div_cancel₀ _ (size_pos n).ne']

end Ordering
end EquivariantThinning
