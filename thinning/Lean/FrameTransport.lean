module

public import FrameRule

@[expose] public section

/-!
# Testing the transported rule on every permutation-invariant label event
-/
open MeasureTheory Set Filter IIDCloud
open scoped Classical
noncomputable section
namespace EquivariantThinning.Tori.Late.Cycle
open Cube EquivariantThinning.Ordering Repair

variable {p n : ℕ} [Fact p.Prime] {S : Type*} [MeasurableSpace S]

def Tracks (F : Family (L p) S) (K : Kernel (L p) n) (T : LabelRule S n) : Prop :=
  ∀ A, Symmetric A → ∀ B, MeasurableSet B → ∅ ∉ B →
    (iid F.law n).real (F.labels ⁻¹' A ∩ T ⁻¹' B) = portion F K A B

def Balanced (K : Kernel (L p) n) : Prop := ∀ h l s, K (shift h ∘ l) s = K l s

namespace Action
variable {F : Family (L p) S} (R : Action F) [StandardBorelSpace S]
variable {T U : LabelRule S n} {K : Kernel (L p) n}

lemma shift_portion (k : Balanced K) (h : ZMod p) (A : Set (Fin n → L p))
    {B : Set (Cloud S)} (m : MeasurableSet B) :
    portion F K ((fun l => shift h ∘ l) ⁻¹' A) (Cloud.move (R.rot h) ⁻¹' B) = portion F K A B := by
  unfold portion
  apply Fintype.sum_equiv ((Equiv.refl (Fin n)).arrowCongr (shift h))
  intro l
  have z : F.freq (shift h ∘ l) = F.freq l := by
    simp only [Family.freq,Function.comp_apply,R.mass]
  change (if shift h ∘ l ∈ A then _ else 0) =
      (if shift h ∘ l ∈ A then F.freq (shift h ∘ l) * ∑ s, K (shift h ∘ l) s *
        event F B (shift h ∘ l) s else 0)
  simp only [z,k h l,fun s => R.rotate_event h l s m]

lemma turn_tracks (k : Balanced K) (t : Row F.G T) (e : Tracks F K T)
    (h : ZMod p) : Tracks F K (R.turn h T) := by
  intro A a B m no
  have p : Symmetric ((fun l => shift h ∘ l) ⁻¹' A) := fun π l => a π (shift h ∘ l)
  have q := (pattern_meas F A).inter (m.preimage (R.turn_rule h t).meas)
  rw [← (R.rot_sample h n).measureReal_preimage q.nullMeasurableSet,← R.shift_portion k h A m,
    ← e _ p _ (m.preimage (move_measurable _))
      (show ∅ ∉ Cloud.move (R.rot h) ⁻¹' B by simpa using no)]
  apply congrArg
  ext x
  simp only [mem_preimage,mem_inter_iff,R.labels_rot,R.turn_on]

lemma center_portion {v : Fin n → ℝ} (d : ∀ s, K (fun _ => none) s = Repair.uniform v s)
    (u : Row R.group U)
    (z : ∀ B, MeasurableSet B → ∅ ∉ B →
      (iid (F.comp none) n).real (U ⁻¹' B) = ∑ i, v i * pointProb (F.comp none) i B)
    {B : Set (Cloud S)} (m : MeasurableSet B) (no : ∅ ∉ B) :
    (iid F.law n).real (binRow F none ∩ U ⁻¹' B) = portion F K (binSet none) B := by
  have b : binRow (n := n) F none = F.row (fun _ => none) :=
    Set.ext fun _ => bin_eq _
  rw [b,F.row_real _ (m.preimage u.meas)]
  have a (s : Rows n) :
      event F B (fun _ => none) s = pointProb (F.comp none) (Repair.size s) B :=
    iid_kept _ _ m
  change F.freq (fun _ : Fin n => none) * (iid (F.comp none) n).real (U ⁻¹' B) = _
  rw [z _ m no,← uniform_sum v (fun i => pointProb (F.comp none) i B)]
  simp only [portion,binSet,mem_ofPred_eq,bin_eq,Finset.sum_ite_eq',Finset.mem_univ,
    ite_true,d,a]

end Action

end EquivariantThinning.Tori.Late.Cycle
