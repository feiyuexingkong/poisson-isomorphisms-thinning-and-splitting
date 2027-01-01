module

public import CloudAvoid

@[expose] public section

/-!
# A nonempty marked Poisson sample cannot be predicted from its positions

The marks can have any diffuse probability law. A predictor returns a
finite marked cloud, so a particular fresh mark almost surely lies
outside its list of guesses. This argument uses the marginal law only.
-/

open MeasureTheory MeasurableSpace Set Filter Function TopologicalSpace IIDCloud
open FinitePoissonSplitting
open scoped ENNReal

noncomputable section
namespace PoissonGroups
namespace Marked

variable {S M : Type*}

open scoped Classical in
def erase (c : Cloud (S × M)) : Cloud S := ⟨c.pts.image Prod.fst⟩

lemma mem_erase (c : Cloud (S × M)) (z : S) :
    z ∈ (erase c).pts ↔ ∃ p ∈ c.pts, p.1 = z := by
  classical
  simp [erase]

@[simp] lemma erase_empty : erase (∅ : Cloud (S × M)) = ∅ := by
  ext z
  simp [mem_erase]

@[simp] lemma erase_eq_empty {c : Cloud (S × M)} : erase c = ∅ ↔ c = ∅ := by
  classical
  constructor
  · intro he
    apply Cloud.ext
    have e : c.pts.image Prod.fst = ∅ := congrArg Cloud.pts he
    exact Finset.image_eq_empty.mp e
  · rintro rfl
    exact erase_empty

lemma erase_sample {n : ℕ} {x : Fin n → S} (hx : Injective x) (y : Fin n → M) :
    erase (sample (fun i => (x i,y i))) = sample x := by
  have h : Injective (fun i => (x i,y i)) := fun _ _ e => hx (congrArg Prod.fst e)
  ext z
  simp [mem_erase,mem_sample hx,mem_sample h]

variable [MeasurableSpace S] [MeasurableSpace M] [StandardBorelSpace S] [StandardBorelSpace M]

omit [StandardBorelSpace M] in
lemma measurable_erase : Measurable (erase (S := S) (M := M)) := by
  let := upgradeStandardBorel S
  refine Eq.mpr (congrArg (fun m : MeasurableSpace (Cloud S) =>
    @Measurable _ _ inferInstance m (erase (M := M))) (avoid_generate (S := S))) ?_
  apply measurable_generateFrom (s := avoidClass S)
  rintro _ ⟨U,hu,rfl⟩
  have eq : erase ⁻¹' avoid U = avoid ((Prod.fst : S × M → S) ⁻¹' U) := by
    ext c
    simp only [mem_preimage,avoid,mem_ofPred_eq,mem_erase]
    constructor
    · exact fun h p hp => h _ ⟨p,hp,rfl⟩
    · rintro h _ ⟨p,hp,rfl⟩
      exact h p hp
  rw [eq]
  exact avoid_meas (hu.preimage measurable_fst)

variable (ν : Measure S) (ρ : Measure M) [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
  [NullSingletonClass ν] [NullSingletonClass ρ]

lemma iid_unpredictable {f : Cloud S → Cloud (S × M)} (hf : Measurable f) (n : ℕ) :
    ∀ᵐ x ∂iid (ν.prod ρ) n, sample x ≠ ∅ → f (erase (sample x)) ≠ sample x := by
  classical
  let pack : (Fin n → S) × (Fin n → M) → (Fin n → S × M) :=
    fun z i => (z.1 i,z.2 i)
  have mp : MeasurePreserving pack ((iid ν n).prod (iid ρ n)) (iid (ν.prod ρ) n) :=
    (measurePreserving_arrowProdEquivProdArrow S M (Fin n)
      (fun _ => ν) (fun _ => ρ)).symm
  have me : MeasurableSet {x : Fin n → S × M | sample x ≠ ∅ →
      f (erase (sample x)) ≠ sample x} := by
    have e : {x : Fin n → S × M | sample x ≠ ∅ → f (erase (sample x)) ≠ sample x} =
        {x | sample x = ∅} ∪ {x | f (erase (sample x)) = sample x}ᶜ := by
      ext
      simp
      tauto
    rw [e]
    exact (measurableSet_eq_fun measurable_sample measurable_const).union
      (measurableSet_eq_fun (hf.comp (measurable_erase.comp measurable_sample))
        measurable_sample).compl
  rw [← mp.map_eq]
  apply (ae_map_iff mp.measurable.aemeasurable me).mpr
  apply (Measure.ae_prod_iff_ae_ae (me.preimage mp.measurable)).mpr
  filter_upwards [ae_injective ν n] with x hx
  by_cases hn : n = 0
  · subst n
    exact ae_of_all _ fun y he => (he (sample_empty _)).elim
  let i : Fin n := ⟨0,by omega⟩
  let U : Set M := ↑((f (sample x)).pts.image Prod.snd)
  have e : ∀ᵐ z ∂ρ, z ∉ U := by
    exact (show U.Finite from Finset.finite_toSet _).countable.ae_notMem ρ
  filter_upwards [(measurePreserving_eval (fun _ : Fin n => ρ) i).quasiMeasurePreserving.ae e]
    with y hy
  intro _ he
  change f (erase (sample (fun j => (x j,y j)))) = sample (fun j => (x j,y j)) at he
  rw [erase_sample hx] at he
  have h : Injective (fun j => (x j,y j)) := fun _ _ eq => hx (congrArg Prod.fst eq)
  apply hy
  exact Finset.mem_image.mpr ⟨(x i,y i),by rw [he]; exact (mem_sample h).mpr ⟨i,rfl⟩,rfl⟩

theorem unpredictable {f : Cloud S → Cloud (S × M)} (hf : Measurable f) (a : ℝ) :
    ∀ᵐ c ∂process (ν.prod ρ) a, c ≠ ∅ → f (erase c) ≠ c := by
  have me : MeasurableSet {c : Cloud (S × M) | c ≠ ∅ → f (erase c) ≠ c} := by
    have e : {c : Cloud (S × M) | c ≠ ∅ → f (erase c) ≠ c} =
        {∅} ∪ {c | f (erase c) = c}ᶜ := by
      ext
      simp
      tauto
    rw [e]
    exact (measurableSet_singleton _).union
      (measurableSet_eq_fun (hf.comp measurable_erase) measurable_id).compl
  unfold process
  apply Measure.ae_sum_iff.mpr
  intro n
  apply Measure.ae_smul_measure
  exact (ae_map_iff measurable_sample.aemeasurable me).mpr (iid_unpredictable ν ρ hf n)

end Marked
end PoissonGroups
