module

public import SeedFrames

@[expose] public section

/-!
# Conull events for an independent field of blocks

An event of positive probability occurs in some block almost surely.
Diffuse labels at eligible sites are almost surely distinct.
-/

open MeasureTheory Set Filter Function IIDCloud EquivariantThinning.Cube
open UniversalPoisson.Codes FinitePoissonSplitting
open scoped ENNReal

noncomputable section
namespace PoissonGroups
namespace Binary

variable {I T : Type*} [MeasurableSpace T] {ρ : Measure T} [IsProbabilityMeasure ρ]

lemma pair_field {i j : I} (ne : i ≠ j) :
    MeasurePreserving (fun x : I → T => (x i,x j))
      (Measure.infinitePi fun _ => ρ) (ρ.prod ρ) := by
  let f : Fin 2 → I := ![i,j]
  have hf : Injective f := by
    change ∀ ⦃u v : Fin 2⦄, f u = f v → u = v
    simp [Fin.forall_fin_two,f,ne,Ne.symm ne]
  exact (measurePreserving_finTwoArrow ρ).comp (mp_restrict_iid ρ hf)

lemma labels_distinct (I : Type*) [Countable I] {u : T → ℝ} {p : T → Prop}
    (mu : Measurable u) (mp : MeasurableSet {x | p x})
    (h : ∀ r, ∀ᵐ x ∂ρ, p x → u x ≠ r) :
    ∀ᵐ v ∂Measure.infinitePi (fun _ : I => ρ),
      ∀ i j, p (v i) → p (v j) → u (v i) = u (v j) → i = j := by
  have ne : ∀ᵐ z ∂ρ.prod ρ, ¬ (p z.2 ∧ u z.2 = u z.1) := by
    apply (Measure.ae_prod_iff_ae_ae
      ((mp.preimage measurable_snd).inter
        (measurableSet_eq_fun (mu.comp measurable_snd) (mu.comp measurable_fst))).compl).mpr
    filter_upwards with x
    filter_upwards [h (u x)] with y hy using fun a => hy a.1 a.2
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
  by_cases eq : i = j
  · exact Eventually.of_forall fun _ _ _ _ => eq
  filter_upwards [(pair_field eq).quasiMeasurePreserving.ae ne] with v hv
  exact fun _ b e => (hv ⟨b,e.symm⟩).elim

lemma tags_distinct (I : Type*) [Countable I] : ∀ᵐ l ∂seeds I, Injective l := by
  have h (r : ℝ) : ∀ᵐ x ∂unitLaw, True → id x ≠ r := by simp [ae_iff]
  filter_upwards [labels_distinct I measurable_id (MeasurableSet.const True) h] with l hl
  exact fun i j => hl i j trivial trivial

lemma some_site (I : Type*) [Infinite I] {P : T → Prop}
    (mp : MeasurableSet {x | P x}) (hp : ρ.real {x | ¬ P x} < 1) :
    ∀ᵐ v ∂Measure.infinitePi (fun _ : I => ρ), ∃ i, P (v i) := by
  let w := Measure.infinitePi fun _ : I => ρ
  let E := {v : I → T | ¬ ∃ i, P (v i)}
  let U := {x | ¬ P x}
  have mU : MeasurableSet U := mp.compl
  have le (n : ℕ) : w.real E ≤ ρ.real U ^ n := by
    let e : Fin n → I := Infinite.natEmbedding I ∘ Fin.val
    have inj : Injective e := (Infinite.natEmbedding I).injective.comp Fin.val_injective
    let A := univ.pi fun _ : Fin n => U
    have ma : MeasurableSet A := MeasurableSet.univ_pi fun _ => mU
    have sub : E ⊆ (fun v : I → T => v ∘ e) ⁻¹' A :=
      fun v hv => mem_univ_pi.mpr fun i y => hv ⟨e i,y⟩
    apply (measureReal_mono sub).trans
    rw [(mp_restrict_iid ρ inj).measureReal_preimage ma.nullMeasurableSet,measureReal_def,
      show A = univ.pi (fun _ : Fin n => U) from rfl,Measure.pi_pi]
    simp [measureReal_def]
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ ρ.real U from measureReal_nonneg) hp
  have hz := le_antisymm (ge_of_tendsto t (Eventually.of_forall le)) measureReal_nonneg
  have e : w E = 0 := by rw [← ofReal_measureReal (measure_ne_top _ _),hz,ENNReal.ofReal_zero]
  exact ae_iff.mpr e

end Binary
end PoissonGroups
