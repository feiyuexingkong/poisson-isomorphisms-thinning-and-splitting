module

public import SeedBlock
public import SeedPainting

@[expose] public section

/-!
# Extracting a uniform seed from a small hidden cloud

A frame translates all positions into real codes. The unordered cloud
of codes is itself encoded by a real. Under an injective frame and a
nonzero count, this random real has no atoms. Its distribution function
is measurable jointly in count, frame and input.
-/

open MeasureTheory Set Filter Function IIDCloud EquivariantThinning.Cube
open UniversalPoisson.Codes FinitePoissonSplitting
open scoped ENNReal

noncomputable section
namespace PoissonGroups
namespace Binary

variable {S T : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    [MeasurableSpace T] {n : ℕ}

def recode (f : S → ℝ) (X : Cloud S) : Cloud ℝ :=
  sample (f ∘ enum (⟨X,rfl⟩ : Class S X.card))

lemma recode_class (f : S → ℝ) (X : Class S n) :
    recode f X = sample (f ∘ enum X) := by
  rcases X with ⟨X,rfl⟩
  rfl

lemma recode_sample (f : S → ℝ) {x : Tuple S n} (hx : Injective x) :
    recode f (sample x) = sample (f ∘ x) := by
  let X : Class S n := ⟨sample x,card_sample hx⟩
  obtain ⟨π,e⟩ := perm_of_sample_eq hx (enum_inj X) (enum_sample X).symm
  rw [show sample x = X.val from rfl,recode_class,e]
  exact sample_perm π (f ∘ x)

lemma recode_move {f h : S → ℝ} (g : S ≃ᵐ S) (e : ∀ x, h (g x) = f x)
    (X : Cloud S) : recode h (X.move g) = recode f X := by
  let C : Class S X.card := ⟨X,rfl⟩
  have r := recode_sample h (g.injective.comp (enum_inj C))
  rw [move_sample,enum_sample] at r
  refine r.trans ?_
  change sample ((h ∘ g) ∘ enum C) = _
  rw [show h ∘ g = f from funext e]
  rfl

lemma recode_meas {f : T → S → ℝ} (mf : Measurable (uncurry f)) :
    Measurable (fun p : T × Cloud S => recode (f p.1) p.2) := by
  apply measurable_by_fiber (measurable_card.comp measurable_snd)
  intro n
  let Y : {p : T × Cloud S | p.2.card = n} → Class S n := fun p => ⟨p.val.2,p.property⟩
  have my : Measurable Y := measurable_subtypeVal.snd.subtype_mk
  have e (p : {p : T × Cloud S | p.2.card = n}) :
      recode (f p.val.1) p.val.2 = sample (f p.val.1 ∘ enum (Y p)) :=
    recode_class _ (Y p)
  simp only [comp_def,e]
  apply measurable_sample.comp
  refine Measurable.of_eval fun i => ?_
  exact mf.comp (measurable_subtypeVal.fst.prodMk
    ((measurable_pi_apply i).comp (measurable_enum.comp my)))

def value (f : S → ℝ) (X : Cloud S) : ℝ := embeddingReal (Cloud ℝ) (recode f X)

lemma value_param {f : T → S → ℝ} (mf : Measurable (uncurry f)) :
    Measurable (fun p : T × Cloud S => value (f p.1) p.2) :=
  (measurable_embeddingReal _).comp (recode_meas mf)

lemma value_meas {f : S → ℝ} (mf : Measurable f) : Measurable (value f) := by
  apply (measurable_embeddingReal _).comp
  apply measurable_on_classes
  intro k
  have e : recode f ∘ (Subtype.val : Class S k → Cloud S) =
      sample ∘ (fun X : Class S k => f ∘ enum X) := funext (recode_class f)
  rw [e]
  exact measurable_sample.comp (Measurable.of_eval fun i =>
    mf.comp ((measurable_pi_apply i).comp measurable_enum))

lemma null_of_avoid {μ : Measure T} {D : Set T} (h : ∀ᵐ x ∂μ, x ∉ D) : μ D = 0 := by
  rw [ae_iff] at h
  simpa only [not_not,ofPred_mem_eq] using h

variable (ν : Measure S) [IsProbabilityMeasure ν] [NullSingletonClass ν]

lemma diffuse_value {f : S → ℝ} (mf : Measurable f) (hf : Injective f) (hn : 0 < n) :
    NullSingletonClass (((iid ν n).map sample).map (value f)) := by
  constructor
  intro t
  rw [Measure.map_apply (value_meas mf) (measurableSet_singleton _),
    Measure.map_apply measurable_sample ((value_meas mf) (measurableSet_singleton _))]
  by_cases e : ∃ C : Cloud ℝ, embeddingReal (Cloud ℝ) C = t
  · obtain ⟨C,rfl⟩ := e
    have fin : (f ⁻¹' (C.pts : Set ℝ)).Finite :=
      C.pts.finite_toSet.preimage hf.injOn
    let i : Fin n := ⟨0,hn⟩
    have q : ∀ᵐ x ∂iid ν n, x i ∉ f ⁻¹' (C.pts : Set ℝ) :=
      (measurePreserving_eval (fun _ : Fin n => ν) i).quasiMeasurePreserving.ae
        (show ∀ᵐ z ∂ν, z ∉ f ⁻¹' (C.pts : Set ℝ) from
          by rw [ae_iff]; simpa only [not_not,ofPred_mem_eq] using fin.measure_zero ν)
    apply null_of_avoid
    filter_upwards [q,ae_injective ν n] with x hx hi
    intro he
    have eq : recode f (sample x) = C :=
      (measurableEmbedding_embeddingReal _).injective he
    rw [recode_sample f hi] at eq
    apply hx
    rw [← eq]
    exact (mem_sample (hf.comp hi)).mpr ⟨i,rfl⟩
  apply null_of_avoid
  exact Eventually.of_forall fun x hx => e ⟨recode f (sample x),hx⟩

end Binary
end PoissonGroups
