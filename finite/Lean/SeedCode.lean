module

public import KernelCode
public import TrialMask
public import Mathlib.Probability.ProductMeasure

@[expose] public section

/-! # Independent countable arrays on a nonatomic standard Borel probability space -/
open MeasureTheory Set Filter Function IIDCloud PoissonGroups EquivariantThinning.Cube
open UniversalPoisson.Codes
noncomputable section
namespace FinitePoissonSplitting
namespace Roles


abbrev Key := ℕ × ℕ × ℤ
abbrev Seed := Key → ℝ

def bank : Measure Seed := Measure.infinitePi fun _ => unitLaw
instance : IsProbabilityMeasure bank := by unfold bank; infer_instance

lemma bank_eval (k : Key) : MeasurePreserving (fun s : Seed => s k) bank unitLaw :=
  ⟨measurable_pi_apply _, Measure.infinitePi_map_eval (fun _ => unitLaw) k⟩

instance : NullSingletonClass bank := by
  constructor
  intro s
  let k : Key := (0,0,0)
  apply measure_mono_null (t := (fun t : Seed => t k) ⁻¹' {s k})
  · exact singleton_subset_iff.mpr rfl
  · rw [(bank_eval k).measure_preimage (measurableSet_singleton _).nullMeasurableSet,
      measure_singleton]

section
variable {S T I : Type*} [MeasurableSpace S] [MeasurableSpace T]
    {ν : Measure S} {μ : Measure T} [IsProbabilityMeasure ν]

lemma mp_array {f : I → S → T} (hf : ∀ i, MeasurePreserving (f i) ν μ) :
    MeasurePreserving (fun x : I → S => fun i => f i (x i))
      (Measure.infinitePi fun _ => ν) (Measure.infinitePi fun _ => μ) := by
  refine ⟨Measurable.of_eval fun i => (hf i).measurable.comp (measurable_pi_apply i),?_⟩
  rw [Measure.infinitePi_map_pi _ (fun i => (hf i).measurable)]
  simp only [fun i => (hf i).map_eq]

lemma mp_tuple [IsProbabilityMeasure μ] {f : S → T} (hf : MeasurePreserving f ν μ) (n : ℕ) :
    MeasurePreserving (fun x : Tuple S n => f ∘ x) (iid ν n) (iid μ n) := by
  have h := mp_array (fun (_ : Fin n) => hf)
  simp only [Measure.infinitePi_eq_pi] at h
  exact h

lemma mp_zip (I : Type*) (ν : Measure S) [IsProbabilityMeasure ν] :
    MeasurePreserving (fun p : (I → S) × (I → S) => fun i => (p.1 i,p.2 i))
      ((Measure.infinitePi fun _ => ν).prod (Measure.infinitePi fun _ => ν))
      (Measure.infinitePi fun _ => ν.prod ν) :=
  ⟨Measurable.of_eval fun i => ((measurable_pi_apply i).comp measurable_fst).prodMk
    ((measurable_pi_apply i).comp measurable_snd),Measure.infinitePi_prod_infinitePi _⟩

lemma mp_combine {f : I → S × S → S} (hf : ∀ i, MeasurePreserving (f i) (ν.prod ν) ν) :
    MeasurePreserving (fun p : (I → S) × (I → S) => fun i => f i (p.1 i,p.2 i))
      ((Measure.infinitePi fun _ => ν).prod (Measure.infinitePi fun _ => ν))
      (Measure.infinitePi fun _ => ν) :=
  (mp_array hf).comp (mp_zip I ν)
end

structure Source {S : Type*} [MeasurableSpace S] (ν : Measure S) where
  read : S → Seed
  write : Seed → S
  unpack : MeasurePreserving read ν bank
  pack : MeasurePreserving write bank ν
  inverse : ∀ᵐ s ∂bank, read (write s) = s

open ProbabilityTheory in
def encoder {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] (ν : Measure S)
    [IsProbabilityMeasure ν] [NullSingletonClass ν] : Code Unit S (fun _ => ν) := by
  have : Nonempty S := Measure.nonempty_of_neZero ν
  have : ∀ t : Unit, NullSingletonClass (Kernel.const Unit ν t) := by
    intro t
    rw [Kernel.const_apply]
    infer_instance
  exact kernelCode (Kernel.const Unit ν)

def source {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] (ν : Measure S)
    [IsProbabilityMeasure ν] [NullSingletonClass ν] : Source ν := by
  let c := encoder ν
  let d := encoder bank
  have m : MeasurePreserving (d.encode ()) bank unitLaw := ⟨d.encode_meas (),d.uniform ()⟩
  refine ⟨d.sample () ∘ c.encode (), c.sample () ∘ d.encode (),
    (show MeasurePreserving (d.sample ()) unitLaw bank from
      ⟨d.sample_meas (),d.law ()⟩).comp ⟨c.encode_meas (),c.uniform ()⟩,
    (show MeasurePreserving (c.sample ()) unitLaw ν from
      ⟨c.sample_meas (),c.law ()⟩).comp m,?_⟩
  filter_upwards [m.quasiMeasurePreserving.ae (c.seed ()),d.value ()] with s hs ht
  simpa only [Function.comp_apply,hs] using ht

namespace Source
variable {S : Type*} [MeasurableSpace S] {ν : Measure S} (D : Source ν)
    [IsProbabilityMeasure ν] {n : ℕ}

def tag (x : S) := D.read x (0,0,0)
omit [IsProbabilityMeasure ν] in
lemma tag_mp : MeasurePreserving D.tag ν unitLaw := (bank_eval _).comp D.unpack

lemma good (n : ℕ) : ∀ᵐ x ∂iid ν n, Injective (D.tag ∘ x) :=
  (mp_tuple D.tag_mp n).quasiMeasurePreserving.ae (ae_injective unitLaw n)

omit [IsProbabilityMeasure ν] in
lemma restore (n : ℕ) : ∀ᵐ z ∂iid bank n, D.read ∘ D.write ∘ z = z := by
  have h : ∀ i : Fin n, ∀ᵐ z ∂iid bank n, D.read (D.write (z i)) = z i :=
    fun i => (measurePreserving_eval (fun _ => bank) i).quasiMeasurePreserving.ae D.inverse
  filter_upwards [ae_all_iff.mpr h] with z hz
  exact funext hz

end Source

end Roles
end FinitePoissonSplitting
