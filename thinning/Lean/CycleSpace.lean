module

public import FrameLaw

@[expose] public section

/-!
# The p labeled circles and their common p-dimensional torus
-/
open MeasureTheory Set Filter IIDCloud
open scoped Classical
noncomputable section
namespace EquivariantThinning.Tori.Late.Cycle
open Cube EquivariantThinning.Ordering Repair

variable {p n : ℕ} [Fact p.Prime] {S : Type*} [MeasurableSpace S]

scoped instance labelsMeasurable (p : ℕ) : MeasurableSpace (L p) := ⊤
scoped instance labelsSingleton (p : ℕ) : MeasurableSingletonClass (L p) := ⟨fun _ => trivial⟩

def J : L p → Finset (ZMod p)
  | none => Finset.univ
  | some i => {i}

lemma J_nonempty (i : L p) : (J i).Nonempty := by cases i <;> simp [J]

abbrev X (p : ℕ) [Fact p.Prime] := Coordinates.X (J (p := p))

abbrev V (p : ℕ) := Coordinates.Vector (ZMod p)

abbrev label (x : X p) := Coordinates.label J x

abbrev value (x : X p) := Coordinates.value J x

abbrev point (i : L p) (z : V p) := Coordinates.point J i z

abbrev translate (z : V p) : X p ≃ᵐ X p := Coordinates.translation J z

def spin (h : ZMod p) (z : V p) : V p := fun i => z (-h + i)

omit [Fact p.Prime] in
lemma spin_zero (z : V p) : spin 0 z = z := by ext; simp [spin]

omit [Fact p.Prime] in
lemma spin_add (g h : ZMod p) (z : V p) : spin (g+h) z = spin g (spin h z) := by
  ext
  simp [spin,add_assoc]

lemma spin_preserves (h : ZMod p) :
    MeasurePreserving (spin h) (Coordinates.product (ZMod p)) (Coordinates.product (ZMod p)) :=
  mp_project (fun _ => haar) (Equiv.addLeft (-h)).injective

lemma shifted_member (h i : ZMod p) (l : L p) :
    i ∈ J (shift h l) ↔ -h + i ∈ J l := by
  cases l with
  | none => simp [J]
  | some j => simp only [shift_some,J,Finset.mem_singleton,neg_add_eq_iff_eq_add]

def rotate (h : ZMod p) (x : X p) : X p :=
  ⟨(shift h (label x),spin h (value x)),fun i hi => x.property _ (mt (shifted_member h i _).mpr hi)⟩

lemma rotate_zero (x : X p) : rotate 0 x = x :=
  Subtype.ext (Prod.ext (shift_zero _) (spin_zero _))

lemma rotate_add (g h : ZMod p) (x : X p) :
    rotate (g+h) x = rotate g (rotate h x) :=
  Subtype.ext (Prod.ext (shift_add g h _) (spin_add g h _))

lemma rotate_meas (h : ZMod p) : Measurable (rotate h) := by
  have l : Measurable (shift h) := measurable_of_countable _
  exact ((l.comp (Coordinates.label_meas J)).prodMk
    ((spin_preserves h).measurable.comp (Coordinates.value_meas J))).subtype_mk

def rot (h : ZMod p) : X p ≃ᵐ X p where
  toFun := rotate h
  invFun := rotate (-h)
  left_inv x := by rw [← rotate_add,neg_add_cancel,rotate_zero]
  right_inv x := by rw [← rotate_add,add_neg_cancel,rotate_zero]
  measurable_toFun := rotate_meas _
  measurable_invFun := rotate_meas _

lemma rot_point (h : ZMod p) (i : L p) (z : V p) : rot h (point i z) = point (shift h i) (spin h z) := by
  refine Subtype.ext (Prod.ext rfl (funext fun k => ?_))
  change Coordinates.project J i z (-h+k) = Coordinates.project J (shift h i) (spin h z) k
  by_cases t : k ∈ J (shift h i)
  · simp only [Coordinates.project,ite_eq_left t,ite_eq_left ((shifted_member h k i).mp t),spin]
  simp only [Coordinates.project,ite_eq_right t,ite_eq_right (mt (shifted_member h k i).mpr t)]

lemma rot_translate (h : ZMod p) (z : V p) (x : X p) :
    rot h (translate z x) = translate (spin h z) (rot h x) :=
  rot_point h (label x) (value x + z)

lemma rot_preserves (h : ZMod p) (i : L p) :
    MeasurePreserving (rot h) (Coordinates.comp J i) (Coordinates.comp J (shift h i)) := by
  refine ⟨(rot h).measurable,?_⟩
  have e : rot h ∘ point i = point (shift h i) ∘ spin h := funext (rot_point h i)
  rw [Coordinates.comp,Measure.map_map (rot h).measurable (Coordinates.point_preserving _ _).measurable,e]
  exact ((Coordinates.point_preserving _ _).comp (spin_preserves h)).map_eq

end EquivariantThinning.Tori.Late.Cycle
