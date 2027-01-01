module

public import RelativeCuts

@[expose] public section

/-!
# Resampling a subproduct
-/
open MeasureTheory Set Filter
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Cube

variable {I J S : Type*} [Fintype I] [Fintype J] [MeasurableSpace S]

lemma mp_project (μ : I → Measure S) [∀ i, IsProbabilityMeasure (μ i)]
    {e : J → I} (he : Function.Injective e) :
    MeasurePreserving (fun x : I → S => x ∘ e) (Measure.pi μ) (Measure.pi fun j => μ (e j)) := by
  have m : Measurable (fun x : I → S => x ∘ e) :=
    Measurable.of_eval fun i => measurable_pi_apply (e i)
  refine ⟨m,(Measure.pi_eq fun A hA => ?_).symm⟩
  let B := Function.extend e A (fun _ => Set.univ)
  have be (i : J) : B (e i) = A i := he.extend_apply A _ i
  have eq : (fun x : I → S => x ∘ e) ⁻¹' univ.pi A =
      (↑(Finset.univ.image e) : Set I).pi B := by
    ext x
    simp only [mem_preimage,Set.mem_pi,Finset.mem_coe,Finset.mem_image,Finset.mem_univ,
      mem_univ,true_and,forall_true_left,Function.comp_apply]
    constructor
    · rintro h _ ⟨i,rfl⟩
      rw [be]
      exact h i
    · intro h i
      rw [← be]
      exact h _ ⟨i,rfl⟩
  rw [Measure.map_apply m (MeasurableSet.univ_pi hA),eq,Measure.pi_pi_finset,
    Finset.prod_image he.injOn]
  simp only [be]

variable (P : I → Prop)

def combine (x : Subtype P → S) (y : I → S) (i : I) :=
  if h : P i then x ⟨i,h⟩ else y i

def part (x : I → S) : Subtype P → S := x ∘ Subtype.val

omit [Fintype I] [MeasurableSpace S] in
lemma part_combine (x : Subtype P → S) (y : I → S) :
    part P (combine P x y) = x := by
  funext i
  simp [part,combine,i.property]

omit [Fintype I] in
lemma combine_meas : Measurable (fun p : (Subtype P → S) × (I → S) => combine P p.1 p.2) := by
  refine Measurable.of_eval fun i => ?_
  by_cases h : P i
  · simp only [combine,dite_eq_left h]
    exact (measurable_pi_apply (⟨i,h⟩ : Subtype P)).comp measurable_fst
  · simp only [combine,dite_eq_right h]
    exact (measurable_pi_apply i).comp measurable_snd

omit [Fintype I] in
lemma part_meas : Measurable (part P (S := S)) :=
  Measurable.of_eval fun i => measurable_pi_apply i.val

variable (μ : I → Measure S) [∀ i, IsProbabilityMeasure (μ i)]

lemma mp_part :
    MeasurePreserving (part P) (Measure.pi μ) (Measure.pi (fun i : Subtype P => μ i.val)) :=
  mp_project μ Subtype.val_injective

lemma mp_combine :
    MeasurePreserving (fun p : (Subtype P → S) × (I → S) => combine P p.1 p.2)
      ((Measure.pi (fun i : Subtype P => μ i.val)).prod (Measure.pi μ)) (Measure.pi μ) := by
  let q := fun i => decide (P i)
  let f := fun p : (Subtype P → S) × (I → S) => combine P p.1 p.2
  let g := Prod.map (part P (S := S)) (id (α := I → S))
  have m : MeasurePreserving g (twice μ)
      ((Measure.pi (fun i : Subtype P => μ i.val)).prod (Measure.pi μ)) :=
    (mp_part P μ).prod (MeasurePreserving.id _)
  have e : f ∘ g = fun p => (turn q p).2 := by
    funext p i
    by_cases h : P i <;> simp [f,g,turn,combine,part,q,h]
  refine ⟨combine_meas P,?_⟩
  change Measure.map f _ = _
  rw [← m.map_eq,Measure.map_map (combine_meas P) m.measurable,e]
  exact (measurePreserving_snd.comp (mp_turn μ q)).map_eq

end Cube
end EquivariantThinning
