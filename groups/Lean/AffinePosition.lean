module

public import CompactOrbits
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Topology.Algebra.Group.Units

@[expose] public section

/-!
# General affine position over a local field

Steinhaus' theorem excludes positive Haar measure on a proper affine
subspace. Refreshing the last coordinate increases the affine dimension
almost surely until the ambient space has been spanned.
-/

open MeasureTheory Set Function Filter TopologicalSpace IIDCloud EquivariantThinning.Cube
open Multiplicative
open scoped Pointwise Topology ENNReal

noncomputable section
namespace PoissonGroups
namespace Affine

variable {F E : Type*} [NontriviallyNormedField F] [ProperSpace F] [NormedAddCommGroup E]
  [NormedSpace F E] [FiniteDimensional F E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]

abbrev V (E : Type*) := Multiplicative E
abbrev Operators (F E : Type*) [NontriviallyNormedField F] [NormedAddCommGroup E]
    [NormedSpace F E] := (E →L[F] E)ˣ

lemma flat_null (η : Measure (V E)) [η.IsHaarMeasure]
    (P : AffineSubspace F E) (hne : P ≠ ⊤) :
    η (toAdd ⁻¹' (P : Set E)) = 0 := by
  let U := toAdd ⁻¹' (P : Set E)
  have me : MeasurableSet U := P.isClosed_of_finiteDimensional.measurableSet.preimage
    continuous_toAdd.measurable
  by_contra hn
  have pos := Measure.div_mem_nhds_one_of_haar_pos η U me (pos_of_ne_zero hn)
  have sub : U / U ⊆ toAdd ⁻¹' (P.direction : Set E) := by
    rintro _ ⟨x,hx,y,hy,rfl⟩
    change toAdd x -ᵥ toAdd y ∈ P.direction
    exact AffineSubspace.vsub_mem_direction (s := P) (show toAdd x ∈ P from hx) (show toAdd y ∈ P from hy)
  have near : (P.direction : Set E) ∈ 𝓝 (0:E) :=
    continuous_ofAdd.continuousAt (mem_of_superset pos sub)
  obtain ⟨x,hx⟩ := nonempty_of_measure_ne_zero hn
  exact hne ((AffineSubspace.direction_eq_top_iff_of_nonempty ⟨toAdd x,hx⟩).mp
    (P.direction.eq_top_of_nonempty_interior' ⟨0,mem_interior_iff_mem_nhds.mpr near⟩))

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} [IsProbabilityMeasure ν]
  {p : S → E}

omit [FiniteDimensional F E] [ProperSpace F] [ProperSpace E] [MeasurableSpace E] [BorelSpace E] in
lemma increase {n : ℕ} {x : Tuple E (n+1)} {y : Tuple E (n+2)}
    (hi : AffineIndependent F x) (sub : range x ⊆ range y) {w : E}
    (hw : w ∈ range y) (out : w ∉ affineSpan F (range x)) :
    AffineIndependent F y := by
  have lt : vectorSpan F (range x) < vectorSpan F (range y) := by
    refine lt_of_le_of_ne (vectorSpan_mono F sub) ?_
    intro e
    have s : affineSpan F (range x) = affineSpan F (range y) :=
      AffineSubspace.eq_of_direction_eq_of_nonempty_of_le
        (by rwa [direction_affineSpan,direction_affineSpan])
        ⟨x 0,subset_affineSpan _ _ ⟨0,rfl⟩⟩ (affineSpan_mono F sub)
    exact out (s.symm ▸ subset_affineSpan F _ hw)
  have dh := Submodule.finrank_lt_finrank_of_lt lt
  rw [AffineIndependent.finrank_vectorSpan hi (Fintype.card_fin _)] at dh
  exact (affineIndependent_iff_le_finrank_vectorSpan F y (Fintype.card_fin _)).mpr dh

variable (F)
lemma general_position (mp : Measurable p)
    (null : ∀ P : AffineSubspace F E, P ≠ ⊤ → ∀ᵐ x ∂ν, p x ∉ P)
    (n : ℕ) (le : n ≤ Module.finrank F E) :
    ∀ᵐ x ∂iid ν (n+1), AffineIndependent F (p ∘ x) := by
  induction n with
  | zero =>
    have : Subsingleton (Fin (0+1)) := inferInstanceAs (Subsingleton (Fin 1))
    exact ae_of_all _ fun _ => affineIndependent_of_subsingleton _ _
  | succ n ih =>
    let i : Fin (n+2) := 0
    have proj := mp_proj ν i.succAboveEmb.injective
    have old := proj.quasiMeasurePreserving.ae (ih (by omega))
    have ref := mp_firstFresh (fun _ : Fin (n+2) => ν) i
    have me : MeasurableSet {x : Tuple S (n+2) | AffineIndependent F (p ∘ x)} :=
      isOpen_setOfPred_affineIndependent.measurableSet.preimage
        (Measurable.of_eval fun j => mp.comp (measurable_pi_apply j))
    unfold iid
    rw [← ref.map_eq]
    apply (ae_map_iff ref.measurable.aemeasurable me).mpr
    apply (Measure.ae_prod_iff_ae_ae (me.preimage ref.measurable)).mpr
    filter_upwards [old] with x hx
    let z := p ∘ x ∘ i.succAbove
    have hz : AffineIndependent F z := hx
    have nt : affineSpan F (range z) ≠ ⊤ := by
      intro e
      have h := (AffineIndependent.affineSpan_eq_top_iff_card_eq_finrank_add_one hz).mp e
      rw [Fintype.card_fin] at h
      omega
    filter_upwards [(measurePreserving_eval (fun _ : Fin (n+2) => ν) i).quasiMeasurePreserving.ae
      (null _ nt)] with y hy
    refine increase hz ?_ ?_ hy
    · rintro _ ⟨j,rfl⟩
      exact ⟨i.succAbove j,by simp only [comp_apply,fresh_neq (i.succAbove_ne j),z]⟩
    · exact ⟨i,by simp only [comp_apply,fresh_eq,eval]⟩

end Affine
end PoissonGroups
