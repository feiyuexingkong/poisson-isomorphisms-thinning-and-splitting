module

public import CloudAvoid
public import CodedSplit
public import PieceRigidity

@[expose] public section

/-!
# Applying a measure-preserving map to a sample

Almost surely the input and its image are both simple, so the image
preserves the size of every selected subconfiguration.
-/

open MeasureTheory Set Function Filter TopologicalSpace IIDCloud EquivariantThinning.Cube
open FinitePoissonSplitting
noncomputable section
namespace PoissonGroups

lemma integral_preserved {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {p : X → Y} (mp : MeasurePreserving p μ ν)
    {f : Y → ℝ} (mf : Measurable f) :
    (∫ x, f (p x) ∂μ) = ∫ y, f y ∂ν := by
  rw [← mp.map_eq,integral_map mp.measurable.aemeasurable mf.aestronglyMeasurable]

variable {S : Type*} {n : ℕ} {T : S → S}

def pushed (T : S → S) (c : Cloud S) : Cloud S := by
  classical
  exact ⟨c.pts.image T⟩

lemma mem_pushed {c : Cloud S} {z : S} :
    z ∈ (pushed T c).pts ↔ ∃ y ∈ c.pts, T y = z := by
  classical
  exact Finset.mem_image

lemma pushed_sample {x : Tuple S n} (hx : Injective x) (ht : Injective (T ∘ x)) :
    pushed T (sample x) = sample (T ∘ x) := by
  ext z
  simp only [mem_pushed,mem_sample ht,mem_sample hx,comp_apply]
  constructor
  · rintro ⟨_,⟨i,rfl⟩,rfl⟩
    exact ⟨i,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨x i,⟨i,rfl⟩,rfl⟩

lemma pushed_card {x : Tuple S n} (hx : Injective x) (ht : Injective (T ∘ x))
    {c : Cloud S} (sub : c ⊆ sample x) :
    (pushed T c).card = c.card := by
  classical
  apply Finset.card_image_of_injOn
  intro y hy z hz h
  obtain ⟨i,rfl⟩ := (mem_sample hx).mp (sub hy)
  obtain ⟨j,rfl⟩ := (mem_sample hx).mp (sub hz)
  exact congrArg x (ht h)

variable [MeasurableSpace S] {ν : Measure S}

lemma tuple_mp [IsProbabilityMeasure ν] (mp : MeasurePreserving T ν ν) (n : ℕ) :
    MeasurePreserving (fun x : Tuple S n => T ∘ x) (iid ν n) (iid ν n) := by
  have m : Measurable (fun x : Tuple S n => T ∘ x) :=
    Measurable.of_eval fun i => mp.measurable.comp (measurable_pi_apply _)
  refine ⟨m,(Measure.pi_eq fun A hA => ?_).symm⟩
  have e : (fun x : Tuple S n => T ∘ x) ⁻¹' univ.pi A = univ.pi (fun i => T ⁻¹' A i) := rfl
  rw [Measure.map_apply m (MeasurableSet.univ_pi hA),e,Measure.pi_pi]
  exact Finset.prod_congr rfl fun i _ => mp.measure_preimage (hA i).nullMeasurableSet

variable [TopologicalSpace S] [SecondCountableTopology S] [T1Space S]
  [BorelSpace S] [StandardBorelSpace S]

lemma measurable_pushed (mt : Measurable T) : Measurable (pushed T) := by
  let m₀ : MeasurableSpace (Cloud S) := inferInstance
  refine Eq.mpr (congrArg (fun m : MeasurableSpace (Cloud S) =>
    @Measurable _ _ m₀ m (pushed T)) (avoid_generate (S := S))) ?_
  apply measurable_generateFrom (s := avoidClass S)
  rintro _ ⟨U,hu,rfl⟩
  have e : pushed T ⁻¹' avoid U = avoid (T ⁻¹' U) := by
    ext c
    simp only [mem_preimage,avoid,mem_ofPred_eq,mem_pushed]
    constructor
    · exact fun h z hz => h (T z) ⟨z,hz,rfl⟩
    · rintro h _ ⟨z,hz,rfl⟩
      exact h z hz
  rw [e]
  exact avoid_meas (mt hu)

end PoissonGroups
