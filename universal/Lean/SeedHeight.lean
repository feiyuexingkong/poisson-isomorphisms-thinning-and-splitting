module

public import SeedField

@[expose] public section

/-!
# A height and one seed for each potential level at a site

These transformations do not read the number of children at any
level. Passive coordinates can be copied straight through.
-/
open MeasureTheory Set Function Filter ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
namespace UniversalPoisson.Tree
open Codes Forest

def pairCode : Code Unit (ℝ × ℝ) (fun _ => unitLaw.prod unitLaw) := by
  let K := Kernel.const Unit (unitLaw.prod unitLaw)
  have : ∀ a, NullSingletonClass (K a) := by
    intro a
    rw [show K a = unitLaw.prod unitLaw from Kernel.const_apply _ _]
    infer_instance
  exact kernelCode K

def arrayCode : Code Unit Stream (fun _ => streamLaw) := by
  let K := Kernel.const Unit streamLaw
  have : ∀ a, NullSingletonClass (K a) := by
    intro a
    rw [show K a = streamLaw from Kernel.const_apply _ _]
    constructor
    intro w
    have mp : MeasurePreserving (fun x : Stream => x 0) streamLaw unitLaw :=
      measurePreserving_eval_infinitePi _ _
    apply measure_mono_null (t := (fun x : Stream => x 0) ⁻¹' {w 0})
    · exact singleton_subset_iff.mpr rfl
    rw [← Measure.map_apply mp.measurable (measurableSet_singleton _),mp.map_eq,measure_singleton]
  exact kernelCode K

variable {I : Type*}

def openPair (w : I → ℝ) : (I → ℝ) × (I → ℝ) :=
  (fun i => (pairCode.sample () (w i)).1,fun i => (pairCode.sample () (w i)).2)

theorem openPair_iso (I : Type*) [Countable I] :
    IsoAt (seeds I) ((seeds I).prod (seeds I)) openPair := by
  have base : IsoAt unitLaw (unitLaw.prod unitLaw) (pairCode.sample ()) :=
    ⟨⟨pairCode.sample_meas _,pairCode.law _⟩,pairCode.encode (),pairCode.encode_meas (),pairCode.seed _⟩
  let split := fun w : I → ℝ × ℝ => (fun i => (w i).1,fun i => (w i).2)
  have m : Measurable split :=
    (Measurable.of_eval fun i => (measurable_pi_apply i).fst).prodMk
      (Measurable.of_eval fun i => (measurable_pi_apply i).snd)
  have a := (zip_iso I).reverse_of_left m (Eventually.of_forall fun _ => rfl)
  exact a.comp (every_coord base)

def openArray (w : I → ℝ) (p : I × ℕ) : ℝ := arrayCode.sample () (w p.1) p.2

theorem openArray_iso (I : Type*) [Countable I] :
    IsoAt (seeds I) (seeds (I × ℕ)) openArray := by
  have base : IsoAt unitLaw streamLaw (arrayCode.sample ()) :=
    ⟨⟨arrayCode.sample_meas _,arrayCode.law _⟩,arrayCode.encode (),arrayCode.encode_meas (),arrayCode.seed _⟩
  let e := (MeasurableEquiv.curry I ℕ ℝ).symm
  have a : MeasurePreserving e (Measure.infinitePi fun _ : I => streamLaw) (seeds (I × ℕ)) :=
    ⟨e.measurable,Measure.infinitePi_map_curry_symm (fun _ _ => unitLaw)⟩
  exact (IsoAt.of_equiv a).comp (every_coord base)

def expose (w : I → ℝ) : (I → ℝ) × ((I × ℕ) → ℝ) :=
  ((openPair w).1,openArray (openPair w).2)

def hide (p : (I → ℝ) × ((I × ℕ) → ℝ)) (i : I) :=
  pairCode.encode () (p.1 i,arrayCode.encode () (fun n => p.2 (i,n)))

theorem hide_meas : Measurable (hide (I := I)) := by
  refine Measurable.of_eval fun i => ?_
  exact (pairCode.encode_meas ()).comp (((measurable_pi_apply i).comp measurable_fst).prodMk
    ((arrayCode.encode_meas ()).comp
      (Measurable.of_eval fun n => (measurable_pi_apply (i,n)).comp measurable_snd)))

variable [Countable I]
theorem expose_iso (I : Type*) [Countable I] :
    IsoAt (seeds I) ((seeds I).prod (seeds (I × ℕ))) expose :=
  ((IsoAt.identity _).prod (openArray_iso I)).comp (openPair_iso I)

theorem close_expose :
    ∀ᵐ w ∂seeds I, hide (expose w) = w := by
  have both : ∀ᵐ u ∂unitLaw, pairCode.encode () (pairCode.sample () u) = u ∧
      arrayCode.encode () (arrayCode.sample () (pairCode.sample () u).2) =
        (pairCode.sample () u).2 := by
    have mp : MeasurePreserving (pairCode.sample ()) unitLaw (unitLaw.prod unitLaw) :=
      ⟨pairCode.sample_meas _,pairCode.law _⟩
    have snd := (measurePreserving_snd (μ := unitLaw) (ν := unitLaw)).comp mp
    exact (pairCode.seed ()).and (snd.quasiMeasurePreserving.ae (arrayCode.seed ()))
  have e (i : I) : ∀ᵐ w ∂seeds I, hide (expose w) i = w i := by
    have mp : MeasurePreserving (fun w : I → ℝ => w i) (seeds I) unitLaw :=
      measurePreserving_eval_infinitePi _ _
    filter_upwards [mp.quasiMeasurePreserving.ae both] with w hw
    simp only [hide,expose,openPair,openArray,hw.2,Prod.mk.eta,hw.1]
  exact (ae_all_iff.mpr e).mono fun _ h => funext h

theorem hide_iso (I : Type*) [Countable I] :
    IsoAt ((seeds I).prod (seeds (I × ℕ))) (seeds I) hide :=
  (expose_iso I).reverse_of_left hide_meas close_expose

end UniversalPoisson.Tree
