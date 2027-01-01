module

public import Categories

@[expose] public section

/-!
# Invariant finite decisions preserving all deletion marginals

The finite-decision lemma of *Poisson splitting on locally compact groups*.
The tests may be signed and need not be invariant. In addition, no label is
ever selected at an input where it had zero weight.
-/
open MeasureTheory Set Filter Topology

noncomputable section
namespace EquivariantThinning
namespace Cube

variable {I S J : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
variable [MeasurableSpace S] [Fintype J]
variable {μ : I → Measure S} [∀ i, IsProbabilityMeasure (μ i)]
variable {G : Set (S ≃ᵐ S)} {z : (I → S) → ℝ}

/-- If resampling any one coordinate leaves an invariant code diffuse,
a finite lottery on a region can be replaced by an invariant partition.
It preserves the mass of each label against every bounded measurable
test that omits some coordinate. -/
theorem finite_decisions (hG : ∀ g ∈ G, ∀ i, MeasurePreserving g (μ i) (μ i))
    (mz : Measurable z) (hd : DiffuseCode μ z) (sz : Invariant G z)
    (B : Set (I → S)) (p : J → (I → S) → ℝ)
    (mp : ∀ j, Measurable (p j)) (sp : ∀ j, Invariant G (p j))
    (bp : ∀ j x, 0 ≤ p j x)
    (total : ∀ x, ∑ j, p j x = B.indicator (fun _ => (1:ℝ)) x) :
    ∃ D : J → Set (I → S), (∀ j, MeasurableSet (D j)) ∧ (∀ j, Stable G (D j)) ∧
      (∀ j, D j ⊆ B) ∧ (∀ x ∈ B, ∃! j, x ∈ D j) ∧
      (∀ j, ∀ x ∈ D j, 0 < p j x) ∧
      (∀ j, ∀ k : (I → S) → ℝ, Measurable k → (∃ i, Omits i k) →
        (∃ C : ℝ, ∀ x, ‖k x‖ ≤ C) →
        ∫ x, (D j).indicator (fun _ => (1:ℝ)) x * k x ∂Measure.pi μ =
        ∫ x, p j x * k x ∂Measure.pi μ) := by
  obtain ⟨q,hq⟩ := exists_obj mz.norm (norm_code hd) (fun _ => norm_nonneg _)
  have mf := obj_meas mz.norm q
  have bf := obj_bound (fun x => norm_nonneg (z x)) q
  have sf : Invariant G (obj (fun x => ‖z x‖) q) := by
    intro g hg x
    simp only [obj,sz g hg]
  have gain := local_gain hG mf bf sf hq
  have ti (k : (I → S) → ℝ) (hk : k ∈ Tests I S) : Integrable k (Measure.pi μ) :=
    Boxes.int_bdd hk.1 hk.2.1
  have labels (j : J) : Purify.Label (action I G) (p j) := by
    refine ⟨mp j,bp j,?_⟩
    rintro _ ⟨g,hg,rfl⟩ x
    exact sp j g hg x
  obtain ⟨D,md,sd,sub,uniq,pos,law⟩ :=
    Purify.partition gain (Boxes.int_bdd mf bf) ti labels B total
  refine ⟨D,md,fun j g hg x => sd j _ ⟨g,hg,rfl⟩ x,sub,uniq,pos,?_⟩
  rintro j k mk ⟨i,hi⟩ ⟨C,hC⟩
  let L := max C 1
  have pl : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have normed : (fun x => k x / L) ∈ Tests I S := by
    refine ⟨mk.div_const _,?_,i,fun x y hy => congrArg (· / L) (hi x y hy)⟩
    intro x
    rw [norm_div,Real.norm_eq_abs L,abs_of_pos pl]
    exact (div_le_one pl).mpr ((hC x).trans (le_max_left _ _))
  have eq := law j _ normed
  simp only [← mul_div_assoc,integral_div] at eq
  exact (div_left_inj₀ pl.ne').mp eq

end Cube
end EquivariantThinning
