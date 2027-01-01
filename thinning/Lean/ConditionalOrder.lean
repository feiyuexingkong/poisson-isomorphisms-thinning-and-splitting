module

public import OrderTiles

@[expose] public section

/-!
# Conditional ordering of the original labels, with a separate uniform variable

The measurable events E ρ specify the final order in the original
labels. Equivariance, label covariance and uniqueness are pointwise.
The joint CDF identity holds against every measurable event omitting
a coordinate, including events that are not invariant under the action.
-/
open MeasureTheory Set Filter IIDCloud
noncomputable section
namespace EquivariantThinning
namespace Ordering
open Cube

variable {S : Type*} [MeasurableSpace S] {n : ℕ}
variable {ν : Measure S} [IsProbabilityMeasure ν] {G : Set (S ≃ᵐ S)}
variable {F : Set (Fin n → S)} {u : (Fin n → S) → ℝ}

structure Conditional (ν : Measure S) (G : Set (S ≃ᵐ S))
    (E : P n → Set (Fin n → S)) (v : (Fin n → S) → ℝ) : Prop where
  meas : ∀ ρ, MeasurableSet (E ρ)
  stable : ∀ ρ, Cube.Stable G (E ρ)
  simple : ∀ ρ, ∀ x ∈ E ρ, Function.Injective x
  relabel : ∀ κ ρ x, perm κ x ∈ E ρ ↔ x ∈ E (κ * ρ)
  unique : UniqueCell E
  full : ∀ᵐ x ∂iid ν n, ∃ ρ, x ∈ E ρ
  vmeas : Measurable v
  vstable : Invariant G v
  vlabel : ∀ κ x, v (perm κ x) = v x
  unit : ∀ x, 0 ≤ v x ∧ v x ≤ 1
  joint : ∀ ρ t, 0 ≤ t → t ≤ 1 → ∀ H, MeasurableSet H → (∃ i, Blind i H) →
    (iid ν n).real ((E ρ ∩ {x | v x ≤ t}) ∩ H) = (t / size n) * (iid ν n).real H

def tiles (F : Set (Fin n → S)) (u : (Fin n → S) → ℝ) (j : P n × P n) :=
  tile F u j.1 1 j.2

def residual (u : (Fin n → S) → ℝ) (j : P n × P n) (x : Fin n → S) :=
  height u (j.2⁻¹ * j.1) (perm j.2 x)

def coin (F : Set (Fin n → S)) (u : (Fin n → S) → ℝ) :=
  patch (tiles F u) (residual u) 0

omit [IsProbabilityMeasure ν] in
lemma coin_at (hf : Domain ν G F) {x : Fin n → S} {ρ π : P n}
    (h : x ∈ tile F u ρ 1 π) :
    coin F u x = height u (π⁻¹ * ρ) (perm π x) :=
  patch_on (tile_unique hf) (residual u) 0 (j := (ρ,π)) h

omit [IsProbabilityMeasure ν] in
lemma coin_unit (hf : Domain ν G F) (u : (Fin n → S) → ℝ) (x : Fin n → S) :
    0 ≤ coin F u x ∧ coin F u x ≤ 1 := by
  by_cases h : ∃ j, x ∈ tiles F u j
  · obtain ⟨⟨ρ,π⟩,hj⟩ := h
    rw [coin_at hf (ρ := ρ) (π := π) hj]
    exact ⟨hj.1.1.le,hj.1.2⟩
  · rw [coin,patch_off _ _ h]
    exact ⟨le_rfl,zero_le_one⟩

omit [IsProbabilityMeasure ν] in
lemma coin_stable (hf : Domain ν G F) (hu : Invariant G u) : Invariant G (coin F u) := by
  intro g hg x
  by_cases h : ∃ j, x ∈ tiles F u j
  · obtain ⟨⟨ρ,π⟩,hj⟩ := h
    have hm := (tile_stable hf hu ρ π 1 g hg x).mpr hj
    rw [coin_at hf hm,coin_at hf (ρ := ρ) (π := π) hj,perm_move,height,height,hu g hg]
  · have h' : ¬∃ j, move g x ∈ tiles F u j := by
      rintro ⟨⟨ρ,π⟩,hj⟩
      exact h ⟨(ρ,π),(tile_stable hf hu ρ π 1 g hg x).mp hj⟩
    rw [coin,patch_off _ _ h',patch_off _ _ h]

omit [IsProbabilityMeasure ν] in
lemma coin_labels (hf : Domain ν G F) (u : (Fin n → S) → ℝ) (κ : P n) (x : Fin n → S) :
    coin F u (perm κ x) = coin F u x := by
  by_cases h : ∃ j, perm κ x ∈ tiles F u j
  · obtain ⟨⟨ρ,π⟩,hj⟩ := h
    have hr := (tile_relabel (F := F) (u := u) (t := 1) κ ρ π x).mp hj
    rw [coin_at hf (ρ := ρ) (π := π) hj,coin_at hf hr,perm_perm,mul_inv_rev,
      mul_assoc,inv_mul_cancel_left]
  · have h' : ¬∃ j, x ∈ tiles F u j := by
      rintro ⟨⟨ρ,π⟩,hj⟩
      refine h ⟨(κ⁻¹ * ρ,κ⁻¹ * π),(tile_relabel κ _ _ x).mpr ?_⟩
      rw [mul_inv_cancel_left,mul_inv_cancel_left]
      exact hj
    rw [coin,patch_off _ _ h,patch_off _ _ h']

omit [IsProbabilityMeasure ν] in
lemma coin_stripe (hf : Domain ν G F) (u : (Fin n → S) → ℝ) (ρ : P n) {t : ℝ} (b : t ≤ 1) :
    stripe F u ρ 1 ∩ {x | coin F u x ≤ t} = stripe F u ρ t := by
  ext x
  constructor
  · rintro ⟨h,hx⟩
    obtain ⟨π,hπ⟩ := mem_iUnion.mp h
    change coin F u x ≤ t at hx
    rw [coin_at hf hπ] at hx
    exact mem_iUnion.mpr ⟨π,⟨hπ.1.1,hx⟩,hπ.2⟩
  · intro h
    obtain ⟨π,hπ⟩ := mem_iUnion.mp h
    have ht := tile_sub b hπ
    refine ⟨mem_iUnion.mpr ⟨π,ht⟩,?_⟩
    change coin F u x ≤ t
    rw [coin_at hf ht]
    exact hπ.1.2

theorem order_of_domain [Nonempty (Fin n)] (hf : Domain ν G F)
    (hc : Cuts (fun _ : Fin n => ν) G) :
    ∃ E : P n → Set (Fin n → S), ∃ v, Conditional ν G E v := by
  obtain ⟨u,hu⟩ := relative_uniform hc hf.meas hf.stable
  refine ⟨fun ρ => stripe F u ρ 1,coin F u,
    fun ρ => stripe_meas hf.meas hu.meas ρ 1,
    fun ρ => stripe_stable hf hu.stable ρ 1,?_,fun κ ρ => stripe_relabel κ ρ,
    stripe_unique hf,stripe_full hf hu,?_,coin_stable hf hu.stable,
    coin_labels hf u,coin_unit hf u,?_⟩
  · intro ρ x hx
    obtain ⟨π,hπ⟩ := mem_iUnion.mp hx
    have inj := hf.simple _ hπ.2
    simpa only [perm,Function.comp_def,Equiv.apply_symm_apply] using inj.comp π.symm.injective
  · exact patch_meas (tile_unique hf)
      (fun j => tile_meas hf.meas hu.meas _ _ _)
      (fun j => (meas_height hu.meas _).comp (meas_perm j.2)) _
  · intro ρ t a b H mh bh
    rw [coin_stripe hf u ρ b]
    exact stripe_fraction hf hu ρ a b mh bh

/-- Proposition 4.1, with the order specified by its labelled measurable events.
The conditional product law is expressed by all deletion tests and thresholds. -/
theorem conditional_order [MeasurableEq S] [NullSingletonClass ν]
    (hG : ∀ g ∈ G, MeasurePreserving g ν ν) (hd : PairStatistic ν G) (hn : 3 ≤ n) :
    ∃ E : P n → Set (Fin n → S), ∃ v, Conditional ν G E v := by
  have h : Nontrivial (Fin n) := by
    rw [← Fintype.one_lt_card_iff_nontrivial,Fintype.card_fin]
    omega
  obtain ⟨F,hf⟩ := domain_of_pair hn hd
  obtain ⟨r,mr,dr,_,ir⟩ := hd
  exact order_of_domain hf (cuts_of_pair hG mr dr ir)

end Ordering
end EquivariantThinning
