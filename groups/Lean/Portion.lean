module

public import SharpTranslations

@[expose] public section

/-!
# Predicting a nonempty part of a marked cloud

All guessed marks form a finite list once the positions are fixed.
Almost surely every true mark avoids this list. The subset being
predicted may itself depend measurably on the marked configuration.
-/

open MeasureTheory MeasurableSpace Set Filter Function TopologicalSpace IIDCloud
open UniversalPoisson.Codes FinitePoissonSplitting
open scoped ENNReal Pointwise

noncomputable section
namespace PoissonGroups

namespace Marked

variable {S M : Type*} [MeasurableSpace S] [MeasurableSpace M]
  [StandardBorelSpace S] [StandardBorelSpace M]
  (ν : Measure S) (ρ : Measure M) [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
  [NullSingletonClass ν] [NullSingletonClass ρ]
  {f : Cloud S → Cloud (S × M)} {g : Cloud (S × M) → Cloud (S × M)}

omit [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
  [NullSingletonClass ν] [NullSingletonClass ρ] in
lemma event_portion (mf : Measurable f) (mg : Measurable g) :
    MeasurableSet {c | g c ≠ ∅ → f (erase c) ≠ g c} := by
  rw [show {c | g c ≠ ∅ → f (erase c) ≠ g c} =
      {c | g c = ∅} ∪ {c | f (erase c) = g c}ᶜ from by ext; simp; tauto]
  exact (measurableSet_eq_fun mg measurable_const).union
    (measurableSet_eq_fun (mf.comp measurable_erase) mg).compl

lemma iid_portion (mf : Measurable f) (mg : Measurable g) (sub : ∀ c, (g c).pts ⊆ c.pts)
    (n : ℕ) : ∀ᵐ x ∂iid (ν.prod ρ) n, g (sample x) ≠ ∅ →
      f (erase (sample x)) ≠ g (sample x) := by
  classical
  let pack : (Fin n → S) × (Fin n → M) → (Fin n → S × M) :=
    fun z i => (z.1 i,z.2 i)
  have mp : MeasurePreserving pack ((iid ν n).prod (iid ρ n)) (iid (ν.prod ρ) n) :=
    (measurePreserving_arrowProdEquivProdArrow S M (Fin n)
      (fun _ => ν) (fun _ => ρ)).symm
  have me := (event_portion mf mg).preimage (measurable_sample (S := S × M) (n := n))
  rw [← mp.map_eq]
  apply (ae_map_iff mp.measurable.aemeasurable me).mpr
  apply (Measure.ae_prod_iff_ae_ae (me.preimage mp.measurable)).mpr
  filter_upwards [ae_injective ν n] with x hx
  let U : Set M := ↑((f (sample x)).pts.image Prod.snd)
  have e : ∀ᵐ z ∂ρ, z ∉ U :=
    (show U.Finite from Finset.finite_toSet _).countable.ae_notMem ρ
  have fresh : ∀ᵐ y ∂iid ρ n, ∀ i, y i ∉ U := ae_all_iff.mpr fun i =>
    (measurePreserving_eval (fun _ : Fin n => ρ) i).quasiMeasurePreserving.ae e
  filter_upwards [fresh] with y hy
  intro ne he
  let Y := sample (fun i => (x i,y i))
  have nz : (g Y).pts ≠ ∅ := fun q => ne (Cloud.ext q)
  obtain ⟨p,hp⟩ := Finset.ne_empty_iff_nonempty.mp nz
  have inj : Injective (fun j => (x j,y j)) := fun _ _ eq => hx (congrArg Prod.fst eq)
  obtain ⟨i,rfl⟩ := (mem_sample inj).mp (sub _ hp)
  change f (erase (sample (fun j => (x j,y j)))) = g Y at he
  rw [erase_sample hx] at he
  exact hy i (Finset.mem_image.mpr ⟨(x i,y i),he.symm ▸ hp,rfl⟩)

theorem portion (mf : Measurable f) (mg : Measurable g)
    (sub : ∀ c, (g c).pts ⊆ c.pts) (a : ℝ) :
    ∀ᵐ c ∂process (ν.prod ρ) a, g c ≠ ∅ → f (erase c) ≠ g c := by
  unfold process
  apply Measure.ae_sum_iff.mpr
  intro n
  apply Measure.ae_smul_measure
  exact (ae_map_iff measurable_sample.aemeasurable (event_portion mf mg)).mpr
    (iid_portion ν ρ mf mg sub n)

end Marked
end PoissonGroups
