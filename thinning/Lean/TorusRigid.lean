module

public import TorusGap

@[expose] public section

/-!
# Components with disjoint coordinates form one orbit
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

omit [Fintype I] [Fintype D] [MeasurableSpace I] [MeasurableSingletonClass I] in
lemma shift_to (x y : X J) (e : label J y = label J x) (z : Vector D)
    (h : ∀ k ∈ J (label J x), z k = value J y k - value J x k) :
    shift J z x = y := by
  refine Eq.trans ?_ (point_eq J y)
  rw [shift,e]
  refine Subtype.ext (Prod.ext rfl (funext fun k => ?_))
  change project J (label J x) (value J x + z) k = project J (label J x) (value J y) k
  by_cases p : k ∈ J (label J x)
  · simp [project,p,h k p]
  · simp [project,p]

omit [Fintype D] in
lemma orbit (x y x' y' : X J) (h : edge J (label J x) (label J y))
    (a : label J x' = label J x) (b : label J y' = label J y) :
    ∃ g ∈ action J, g x = x' ∧ g y = y' := by
  let z := fun k => if k ∈ J (label J x) then value J x' k - value J x k
    else value J y' k - value J y k
  refine ⟨translation J z,⟨z,rfl⟩,shift_to J x x' a z (fun k hk => ite_eq_left hk),
    shift_to J y y' b z ?_⟩
  intro k hk
  have e : k ∉ J (label J x) := fun p => h ⟨k,Finset.mem_inter.mpr ⟨p,hk⟩⟩
  exact ite_eq_right e

omit [Fintype I] [Fintype D] [MeasurableSpace I] [MeasurableSingletonClass I] in
lemma edge_iff_disjoint (i j) : edge J i j ↔ Disjoint (J i) (J j) := by
  simp [edge,Finset.disjoint_iff_inter_eq_empty]

/-- The concrete model. Only the finite coordinate sets, nonemptiness and
the positive normalized weights enter this definition. -/
def family (w : I → ℝ) (pos : ∀ i, 0 < w i) (total : ∑ i, w i = 1) :
    Family I (X J) where
  w := w
  pos := pos
  total := total
  label := label J
  fibre i := (label_meas J) (measurableSet_singleton i)
  comp := comp J
  prob := comp_prob J
  support := support J
  G := action J
  stable := by rintro _ ⟨z,rfl⟩ _; rfl
  preserves := by rintro _ ⟨z,rfl⟩; exact preserves J z
  edge := edge J
  symm := edge_symm J
  irrefl := by
    intro i
    rw [edge,Finset.inter_self]
    exact not_not.mpr (nonempty i)
  orbit := orbit J
  angle := angle J nonempty
  measurable := angle_meas J nonempty
  invariant := by rintro _ ⟨z,rfl⟩; exact angle_invariant J nonempty z
  opposite := opposite J nonempty
  uniform := uniform J nonempty
  diffuse := diffuse J nonempty

end Coordinates
end Tori
end EquivariantThinning
