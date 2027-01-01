module

public import TorusSpace

@[expose] public section

/-!
# Angular differences on shared coordinates
-/
open MeasureTheory Set Filter
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Tori
namespace Coordinates

variable {I D : Type*} [Fintype I] [Fintype D]
variable [MeasurableSpace I] [MeasurableSingletonClass I]
variable (J : I → Finset D) (nonempty : ∀ i, (J i).Nonempty)

def edge (i j : I) := ¬(J i ∩ J j).Nonempty

omit [Fintype I] [Fintype D] [MeasurableSpace I] [MeasurableSingletonClass I] in
lemma edge_symm {i j} (h : edge J i j) : edge J j i := by
  rwa [edge,Finset.inter_comm]

def common (i j : I) :=
  if h : (J i ∩ J j).Nonempty then h.choose else (nonempty i).choose

omit [Fintype I] [Fintype D] [MeasurableSpace I] [MeasurableSingletonClass I] in
lemma common_mem {i j} (h : ¬ edge J i j) :
    common J nonempty i j ∈ J i ∧ common J nonempty i j ∈ J j := by
  have k := not_not.mp h
  rw [common,dite_eq_left k]
  exact Finset.mem_inter.mp k.choose_spec

omit [Fintype I] [Fintype D] [MeasurableSpace I] [MeasurableSingletonClass I] in
lemma common_symm {i j} (h : ¬ edge J i j) :
    common J nonempty i j = common J nonempty j i := by
  have k := not_not.mp h
  simp only [common,Finset.inter_comm (J j) (J i),dite_eq_left k]

def direction (x y : X J) (k : D) := value J y k - value J x k

def angle (p : X J × X J) :=
  if edge J (label J p.1) (label J p.2) then (0:ℝ)
  else turn (direction J p.1 p.2 (common J nonempty (label J p.1) (label J p.2)))

omit [Fintype D] [Fintype I] [MeasurableSingletonClass I] in
lemma direction_meas (k : D) : Measurable (fun p : X J × X J => direction J p.1 p.2 k) :=
  ((measurable_pi_apply k).comp ((value_meas J).comp measurable_snd)).sub
    ((measurable_pi_apply k).comp ((value_meas J).comp measurable_fst))

omit [Fintype D] in
lemma angle_meas : Measurable (angle J nonempty) := by
  intro B m
  let A (i j : I) := {p : X J × X J | (if edge J i j then (0:ℝ)
    else turn (direction J p.1 p.2 (common J nonempty i j))) ∈ B}
  have ma (i j) : MeasurableSet (A i j) := by
    by_cases h : edge J i j
    · by_cases e : (0:ℝ) ∈ B <;> simp [A,h,e]
    · simp only [A,ite_eq_right h]
      exact (turn_measurable.comp (direction_meas J (common J nonempty i j))) m
  have e : angle J nonempty ⁻¹' B = ⋃ i, ⋃ j,
      ({x | label J x = i} ×ˢ {y | label J y = j}) ∩ A i j := by
    ext p
    simp [angle,A,and_assoc]
  rw [e]
  have b (i) : MeasurableSet {x | label J x = i} :=
    (label_meas J) (measurableSet_singleton _)
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j =>
    ((b i).prod (b j)).inter (ma i j)

omit [Fintype D] [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I] in
lemma angle_invariant (z : Vector D) (x y : X J) :
    angle J nonempty (shift J z x,shift J z y) = angle J nonempty (x,y) := by
  by_cases e : edge J (label J x) (label J y)
  · exact (ite_eq_left e).trans (ite_eq_left e).symm
  have m := common_mem J nonempty e
  refine (ite_eq_right e).trans (Eq.trans ?_ (ite_eq_right e).symm)
  congr 1
  let k := common J nonempty (label J x) (label J y)
  change project J (label J y) (value J y + z) k - project J (label J x) (value J x + z) k =
    value J y k - value J x k
  simp [project,k,m]

omit [Fintype D] [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I] in
lemma opposite (x y : X J) (h : ¬edge J (label J x) (label J y)) :
    1 ≤ angle J nonempty (x,y) + angle J nonempty (y,x) := by
  have k : ¬edge J (label J y) (label J x) := mt (edge_symm J) h
  simp only [angle,ite_eq_right h,ite_eq_right k,← common_symm J nonempty h,direction]
  rw [← neg_sub (value J y _) (value J x _)]
  exact turn_opposite _

lemma angle_law (x : X J) (j : I) (h : ¬edge J (label J x) j) :
    (comp J j).map (fun y => angle J nonempty (x,y)) = haar.map turn := by
  let k := common J nonempty (label J x) j
  have a : k ∈ J j := (common_mem J nonempty h).2
  have p : MeasurePreserving (fun z : Vector D => z k - value J x k) (product D) haar :=
    (measurePreserving_sub_right haar _).comp (measurePreserving_eval (fun _ => haar) k)
  have e : (fun y => angle J nonempty (x,y)) ∘ point J j =
      turn ∘ (fun z : Vector D => z k - value J x k) := by
    funext z
    change (if edge J (label J x) j then (0:ℝ)
      else turn (project J j z k - value J x k)) = turn (z k - value J x k)
    rw [ite_eq_right h,project,ite_eq_left a]
  have m : Measurable (fun y => angle J nonempty (x,y)) :=
    (angle_meas J nonempty).comp measurable_prodMk_left
  rw [comp,Measure.map_map m (point_preserving J j).measurable,e,
    ← Measure.map_map turn_measurable p.measurable,p.map_eq]

lemma uniform (x : X J) (j : I) (h : ¬edge J (label J x) j) (t : ℝ) (ht : t ∈ Icc 0 1) :
    (comp J j).real {y | angle J nonempty (x,y) < t} = t := by
  have m : Measurable (fun y => angle J nonempty (x,y)) :=
    (angle_meas J nonempty).comp measurable_prodMk_left
  change (comp J j).real ((fun y => angle J nonempty (x,y)) ⁻¹' Iio t) = t
  rw [measureReal_def,← Measure.map_apply m measurableSet_Iio,angle_law J nonempty x j h,
    Measure.map_apply turn_measurable measurableSet_Iio]
  exact turn_uniform ht.1 ht.2

lemma diffuse (x : X J) (j : I) (h : ¬edge J (label J x) j) (t : ℝ) :
    ∀ᵐ y ∂comp J j, angle J nonempty (x,y) ≠ t := by
  have m : Measurable (fun y => angle J nonempty (x,y)) :=
    (angle_meas J nonempty).comp measurable_prodMk_left
  change ∀ᵐ y ∂comp J j, angle J nonempty (x,y) ∉ ({t} : Set ℝ)
  rw [← ae_map_iff m.aemeasurable (measurableSet_singleton t).compl,angle_law J nonempty x j h]
  exact (ae_map_iff turn_measurable.aemeasurable (measurableSet_singleton t).compl).mpr
    (turn_diffuse t)

end Coordinates
end Tori
end EquivariantThinning
