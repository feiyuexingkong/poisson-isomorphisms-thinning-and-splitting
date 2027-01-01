module

public import ConditionalOrder

@[expose] public section

/-!
# Ordering conditional on a membership pattern

The usual deletion marginal ignores one coordinate. For picking an
eligible point we also need to know whether that coordinate belongs
to a prescribed invariant set. Cutting the fundamental domain separately
on each finite membership pattern gives the stronger identities.
-/
open MeasureTheory Set Filter IIDCloud
noncomputable section
namespace EquivariantThinning
namespace Ordering
open Cube

variable {S : Type*} [MeasurableSpace S] {n : ℕ}
variable {ν : Measure S} [IsProbabilityMeasure ν] {G : Set (S ≃ᵐ S)} {K : Set S}
variable {F H : Set (Fin n → S)} {u : (Fin n → S) → ℝ} {t : ℝ}

structure InvariantSet (G : Set (S ≃ᵐ S)) (K : Set S) : Prop where
  meas : MeasurableSet K
  stable : ∀ g ∈ G, ∀ x, g x ∈ K ↔ x ∈ K

abbrev Mask (n : ℕ) := Fin n → Bool

def band (K : Set S) (q : Mask n) : Set (Fin n → S) :=
  {x | ∀ i, x i ∈ K ↔ q i = true}

omit [MeasurableSpace S] in
lemma band_full (K : Set S) (x : Fin n → S) : ∃ q, x ∈ band K q := by
  classical
  exact ⟨fun i => decide (x i ∈ K),fun i => (decide_eq_true_iff).symm⟩

omit [MeasurableSpace S] in
lemma band_unique (K : Set S) : UniqueCell (band (n := n) K) := by
  intro x i j a b
  funext k
  have e := (a k).symm.trans (b k)
  cases hi : i k <;> cases hj : j k <;> simp [hi,hj] at e ⊢

lemma band_meas (m : MeasurableSet K) (q : Mask n) : MeasurableSet (band K q) := by
  have e : band K q = ⋂ i, {x : Fin n → S | x i ∈ K ↔ q i = true} := by
    ext x
    simp [band]
  rw [e]
  refine MeasurableSet.iInter fun i => ?_
  by_cases h : q i = true
  · simp only [h,iff_true]
    exact m.preimage (measurable_pi_apply i)
  · have eq : {x : Fin n → S | x i ∈ K ↔ q i = true} =
        ((fun x : Fin n → S => x i) ⁻¹' K)ᶜ := by ext x; simp [h]
    rw [eq]
    exact (m.preimage (measurable_pi_apply i)).compl

lemma band_stable (k : InvariantSet G K) (q : Mask n) : Cube.Stable G (band K q) := by
  intro g hg x
  exact forall_congr' fun i => iff_congr (k.stable g hg _) Iff.rfl

omit [MeasurableSpace S] in
lemma band_perm (π : P n) (q : Mask n) :
    perm π ⁻¹' band K (q ∘ π) = band K q := by
  ext x
  constructor
  · intro h i
    simpa only [perm,Function.comp_apply,Equiv.apply_symm_apply] using h (π.symm i)
  · exact fun h i => h (π i)

structure Marked (ν : Measure S) (G : Set (S ≃ᵐ S)) (F : Set (Fin n → S))
    (K : Set S) (u : (Fin n → S) → ℝ) : Prop where
  cell : ∀ q : Mask n, RelativeUniform (fun _ => ν) G (F ∩ band K q) u

omit [IsProbabilityMeasure ν] in
lemma Marked.meas (h : Marked ν G F K u) : Measurable u :=
  (h.cell (fun _ => false)).meas

omit [IsProbabilityMeasure ν] in
lemma Marked.stable (h : Marked ν G F K u) : Invariant G u :=
  (h.cell (fun _ => false)).stable

theorem marked_exists [Nonempty (Fin n)] (hf : Domain ν G F) (k : InvariantSet G K)
    (cuts : Cuts (fun _ : Fin n => ν) G) :
    ∃ u, Marked ν G F K u := by
  have st (q : Mask n) : Cube.Stable G (F ∩ band K q) :=
    fun g hg x => and_congr (hf.stable g hg x) (band_stable k q g hg x)
  choose v hv using fun q : Mask n =>
    relative_uniform cuts (hf.meas.inter (band_meas k.meas q)) (st q)
  let u := patch (band K) v 0
  have e (q : Mask n) (x : Fin n → S) (hx : x ∈ band K q) : u x = v q x :=
    patch_on (band_unique K) v 0 hx
  refine ⟨u,⟨fun q => ⟨patch_meas (band_unique K) (band_meas k.meas)
    (fun j => (hv j).meas) _,?_,?_,?_⟩⟩⟩
  · intro g hg x
    obtain ⟨i,hi⟩ := band_full K x
    rw [e i _ ((band_stable k i _ hg _).mpr hi),e i x hi,(hv i).stable g hg x]
  · intro x
    obtain ⟨i,hi⟩ := band_full K x
    rw [e i x hi]
    exact (hv i).unit x
  · intro a l r
    have eq : {x | u x ≤ a} ∩ (F ∩ band K q) = {x | v q x ≤ a} ∩ (F ∩ band K q) := by
      ext x
      by_cases h : x ∈ band K q
      · simp [e _ _ h,h]
      · simp [h]
    rw [eq]
    exact (hv q).law _ l r

theorem marked_fraction (hf : Domain ν G F) (k : InvariantSet G K)
    (uf : Marked ν G F K u) (ρ : P n) (a : 0 ≤ t) (b : t ≤ 1)
    (q : Mask n) (mh : MeasurableSet H) (bh : ∃ i, Blind i H) :
    (iid ν n).real (stripe F u ρ t ∩ (band K q ∩ H)) =
      (t / size n) * (iid ν n).real (band K q ∩ H) := by
  let L := fun π : P n => perm π ⁻¹' F
  let A := band K q ∩ H
  have ma : MeasurableSet A := (band_meas k.meas q).inter mh
  have ml (π) : MeasurableSet (L π) := hf.meas.preimage (meas_perm π)
  have d : Pairwise (Function.onFun Disjoint (fun π => L π ∩ A)) := by
    intro π σ ne
    exact disjoint_left.mpr fun x h j => ne (hf.unique x π σ h.1 j.1)
  have eq : (⋃ π, L π ∩ A) =ᵐ[iid ν n] A := by
    filter_upwards [hf.full] with x hx
    exact ⟨fun h => (mem_iUnion.mp h).elim (fun _ hy => hy.2),fun h =>
      mem_iUnion.mpr (hx.elim (fun π hp => ⟨π,hp,h⟩))⟩
  have dt : Pairwise (Function.onFun Disjoint (fun π => tile F u ρ t π ∩ A)) := by
    intro π σ ne
    exact disjoint_left.mpr fun x h j => ne (hf.unique x π σ h.1.2 j.1.2)
  have law (π : P n) : (iid ν n).real (tile F u ρ t π ∩ A) =
      (t / size n) * (iid ν n).real (L π ∩ A) := by
    have mf := hf.meas.inter (band_meas k.meas (q ∘ π))
    have frac := wedge_frac (uf.cell (q ∘ π)) mf (π⁻¹ * ρ) a b
    have h := frac_perm π (meas_wedge uf.meas mf _ _) mf frac H mh bh
    simpa only [L,A,tile,wedge,preimage_inter,band_perm,inter_assoc] using h
  change (iid ν n).real (stripe F u ρ t ∩ A) = _ * (iid ν n).real A
  rw [stripe,iUnion_inter,measureReal_iUnion_fintype dt (fun π =>
    (tile_meas hf.meas uf.meas ρ t π).inter ma),← measureReal_congr eq,
    measureReal_iUnion_fintype d (fun π => (ml π).inter ma),Finset.mul_sum]
  exact Finset.sum_congr rfl fun π _ => law π

end Ordering
end EquivariantThinning
