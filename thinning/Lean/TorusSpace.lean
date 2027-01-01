module

public import Angle
public import TorusFamily

@[expose] public section

/-!
# A disjoint union of labelled coordinate tori

A point consists of a label and an angle vector, with zero in every
coordinate absent at that label. Component measures are projections
of normalized product Haar probability. No extra coordinates are
available to a rule.
-/
open MeasureTheory Set Filter
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Tori
namespace Coordinates

variable {I D : Type*} [Fintype I] [Fintype D]
variable [MeasurableSpace I] [MeasurableSingletonClass I]
variable (J : I → Finset D)

abbrev Vector (D : Type*) := D → UnitAddCircle

def space := {p : I × Vector D | ∀ k, k ∉ J p.1 → p.2 k = 0}

abbrev X := ↥(space J)

lemma measurable_space : MeasurableSet (space J) := by
  have e : space J = ⋂ k : D,
      {p : I × Vector D | p.1 ∈ {i | k ∈ J i}} ∪ {p | p.2 k = 0} := by
    ext p
    simp [space,imp_iff_not_or]
  rw [e]
  exact MeasurableSet.iInter fun k => (((to_countable {i | k ∈ J i}).measurableSet).preimage
    measurable_fst).union (measurableSet_eq_fun
      ((measurable_pi_apply k).comp measurable_snd) measurable_const)

instance : StandardBorelSpace (X J) := (measurable_space J).standardBorel

def label (x : X J) := x.val.1

def value (x : X J) := x.val.2

omit [Fintype I] [Fintype D] [MeasurableSingletonClass I] in
lemma label_meas : Measurable (label J) :=
  measurable_fst.comp measurable_subtypeVal

omit [Fintype I] [Fintype D] [MeasurableSingletonClass I] in
lemma value_meas : Measurable (value J) :=
  measurable_snd.comp measurable_subtypeVal

def project (i : I) (z : Vector D) (k : D) := if k ∈ J i then z k else 0

omit [Fintype D] in
lemma project_meas : Measurable (fun p : I × Vector D => project J p.1 p.2) := by
  refine Measurable.of_eval fun k => ?_
  exact Measurable.ite (((to_countable {i | k ∈ J i}).measurableSet).preimage measurable_fst)
    ((measurable_pi_apply k).comp measurable_snd) measurable_const

def point (i : I) (z : Vector D) : X J :=
  ⟨(i,project J i z),fun _ h => ite_eq_right h⟩

omit [Fintype D] in
lemma point_meas : Measurable (fun p : I × Vector D => point J p.1 p.2) :=
  (measurable_fst.prodMk (project_meas J)).subtype_mk

omit [Fintype D] [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I] in
lemma point_eq (x : X J) : point J (label J x) (value J x) = x := by
  refine Subtype.ext (Prod.ext rfl (funext fun k => ?_))
  by_cases h : k ∈ J (label J x)
  · exact ite_eq_left h
  · exact (ite_eq_right h).trans (x.property k h).symm

def shift (z : Vector D) (x : X J) :=
  point J (label J x) (value J x + z)

omit [Fintype D] [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I] in
lemma shift_shift (z u : Vector D) (x : X J) :
    shift J u (shift J z x) = shift J (z+u) x := by
  refine Subtype.ext (Prod.ext rfl (funext fun k => ?_))
  change project J (label J x) (project J (label J x) (value J x + z) + u) k =
    project J (label J x) (value J x + (z+u)) k
  by_cases h : k ∈ J (label J x) <;> simp [project,h,add_assoc]

omit [Fintype D] [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I] in
lemma shift_zero (x : X J) : shift J 0 x = x := by
  rw [shift,add_zero,point_eq]

omit [Fintype D] in
lemma shift_meas (z : Vector D) : Measurable (shift J z) :=
  (point_meas J).comp ((label_meas J).prodMk ((value_meas J).add measurable_const))

def translation (z : Vector D) : X J ≃ᵐ X J where
  toFun := shift J z
  invFun := shift J (-z)
  left_inv x := by rw [shift_shift,add_neg_cancel,shift_zero]
  right_inv x := by rw [shift_shift,neg_add_cancel,shift_zero]
  measurable_toFun := shift_meas J z
  measurable_invFun := shift_meas J (-z)

def action := range (translation J)

def product (D : Type*) [Fintype D] : Measure (Vector D) := Measure.pi fun _ => haar

instance : IsProbabilityMeasure (product D) := by unfold product; infer_instance

def comp (i : I) := (product D).map (point J i)

lemma point_preserving (i : I) : MeasurePreserving (point J i) (product D) (comp J i) :=
  ⟨(point_meas J).comp measurable_prodMk_left,rfl⟩

instance comp_prob (i : I) : IsProbabilityMeasure (comp J i) :=
  (Measure.isProbabilityMeasure_map_iff (point_preserving J i).measurable.aemeasurable).mpr
    inferInstance

lemma support (i : I) : ∀ᵐ x ∂comp J i, label J x = i := by
  exact (ae_map_iff (point_preserving J i).measurable.aemeasurable
    (measurableSet_eq_fun (label_meas J) measurable_const)).mpr
    (Eventually.of_forall fun _ => rfl)

lemma preserves (z : Vector D) (i : I) :
    MeasurePreserving (translation J z) (comp J i) (comp J i) := by
  have p : MeasurePreserving (fun u : Vector D => u + z) (product D) (product D) :=
    measurePreserving_pi (fun _ => haar) (fun _ => haar)
      (f := fun k x => x + z k) (fun k => measurePreserving_add_right _ _)
  have e : (translation J z) ∘ (point J i) = point J i ∘ (fun u => u + z) := by
    ext u : 1
    refine Subtype.ext (Prod.ext rfl (funext fun k => ?_))
    change project J i (project J i u + z) k = project J i (u+z) k
    by_cases h : k ∈ J i <;> simp [project,h]
  refine ⟨(translation J z).measurable,?_⟩
  rw [comp,Measure.map_map (translation J z).measurable (point_preserving J i).measurable,e]
  exact ((point_preserving J i).comp p).map_eq

end Coordinates
end Tori
end EquivariantThinning
