module

public import CyclicQuota

@[expose] public section

/-!
# Extension of the translation action by simultaneous cyclic shifts
-/
open MeasureTheory Set Filter IIDCloud
open scoped Classical
noncomputable section
namespace EquivariantThinning.Tori.Late.Cycle
open Cube EquivariantThinning.Ordering Repair

variable {p n : ℕ} [Fact p.Prime] {S : Type*} [MeasurableSpace S]

lemma move_measurable [StandardBorelSpace S] (g : S ≃ᵐ S) : Measurable (Cloud.move g) := by
  apply IIDCloud.measurable_iff.mpr
  intro m
  have e : Cloud.move g ∘ sample (n := m) = sample ∘ (fun x => g ∘ x) :=
    funext fun x => (move_sample _ _).symm
  rw [e]
  exact measurable_sample.comp (Measurable.of_eval fun i => g.measurable.comp (measurable_pi_apply _))

lemma move_trans (g h : S ≃ᵐ S) (x : Cloud S) :
    (x.move g).move h = x.move (g.trans h) := by
  apply Cloud.ext
  exact Finset.map_map _ _ _

lemma move_sub (g : S ≃ᵐ S) {x y : Cloud S} (h : x ⊆ y) : x.move g ⊆ y.move g :=
  fun _ q => by
    obtain ⟨z,hz,e⟩ := Finset.mem_map.mp q
    exact Finset.mem_map.mpr ⟨_,h hz,e⟩

structure Action (F : Family (L p) S) where
  rot : ZMod p → S ≃ᵐ S
  zero : ∀ x, rot 0 x = x
  add : ∀ g h x, rot (g+h) x = rot g (rot h x)
  label : ∀ h x, F.label (rot h x) = shift h (F.label x)
  mass : ∀ h i, F.w (shift h i) = F.w i
  comp : ∀ h i, MeasurePreserving (rot h) (F.comp i) (F.comp (shift h i))
  center : ∀ i, ¬F.edge i none
  id : MeasurableEquiv.refl S ∈ F.G
  conjugate : ∀ h, ∀ g ∈ F.G, ∃ t ∈ F.G, ∀ x, rot h (g x) = t (rot h x)

namespace Action
variable {F : Family (L p) S} (R : Action F)

def group := {g | ∃ h, ∃ t ∈ F.G, g = t.trans (R.rot h)}

lemma shift_mem (h) : R.rot h ∈ R.group := ⟨h,_,R.id,rfl⟩

lemma trans_mem {g} (hg : g ∈ F.G) : g ∈ R.group := by
  refine ⟨0,g,hg,?_⟩
  ext x
  exact (R.zero _).symm

lemma rot_neg (h : ZMod p) (x : S) : R.rot (-h) (R.rot h x) = x := by
  rw [← R.add,neg_add_cancel,R.zero]

lemma neg_rot (h : ZMod p) (x : S) : R.rot h (R.rot (-h) x) = x := by
  rw [← R.add,add_neg_cancel,R.zero]

lemma rotate_law (h : ZMod p) : MeasurePreserving (R.rot h) F.law F.law := by
  refine ⟨(R.rot h).measurable,?_⟩
  ext B m
  rw [Measure.map_apply (R.rot h).measurable m]
  apply ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _) |>.mp
  rw [← measureReal_def,← measureReal_def,F.law_real (m.preimage (R.rot h).measurable),F.law_real m]
  apply Fintype.sum_equiv (shift h)
  intro i
  rw [R.mass,(R.comp h i).measureReal_preimage m.nullMeasurableSet]

lemma rot_sample (h : ZMod p) (m : ℕ) :
    MeasurePreserving (fun x => R.rot h ∘ x) (iid F.law m) (iid F.law m) :=
  measurePreserving_pi (fun _ => F.law) (fun _ => F.law) (f := fun _ => ⇑(R.rot h))
    (fun _ => R.rotate_law h)

lemma rot_components (h : ZMod p) (l : Fin n → L p) :
    MeasurePreserving (fun x => R.rot h ∘ x) (F.components l) (F.components (shift h ∘ l)) :=
  measurePreserving_pi (fun i => F.comp (l i)) (fun i => F.comp (shift h (l i)))
    (f := fun _ => ⇑(R.rot h)) (fun i => R.comp h (l i))

lemma labels_rot (h : ZMod p) (x : Fin n → S) :
    F.labels (R.rot h ∘ x) = shift h ∘ F.labels x := funext fun _ => R.label _ _

lemma rotate_event [StandardBorelSpace S] (h : ZMod p) (l : Fin n → L p) (s : Rows n)
    {B : Set (Cloud S)} (m : MeasurableSet B) :
    event F B (shift h ∘ l) s = event F (Cloud.move (R.rot h) ⁻¹' B) l s := by
  rw [event,event,← (R.rot_components h l).measureReal_preimage
    (m.preimage (kept_meas _)).nullMeasurableSet]
  congr 1
  ext x
  simp only [mem_preimage,kept_move]

end Action

end EquivariantThinning.Tori.Late.Cycle
