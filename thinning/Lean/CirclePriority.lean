module

public import DirectedGap

@[expose] public section

/-!
# A cyclic priority for a pure configuration other than the obstructed orbit
-/
open MeasureTheory Set Filter IIDCloud
open scoped Classical
noncomputable section
namespace EquivariantThinning.Tori.Late.Cycle
open Cube EquivariantThinning.Ordering Repair

variable {p n : ℕ} [Fact p.Prime] {S : Type*} [MeasurableSpace S]
open Family Counts TV CircleRows
namespace Density
variable (D : Density)

abbrev Edge (n : ℕ) := Fin n × Fin n

def valid (l : Fin n → L p) (z : Edge n) : Prop :=
  (∀ i, l i ≠ none) ∧ l z.1 = l z.2 ∧
    (z.1 = z.2 ↔ Function.Injective l ∧ n < p)

def priority (x : Fin n → X p) (z : Edge n) : ℝ :=
  if z.1 = z.2 then score ((D.model p).labels x) z.1 else (D.model p).angle (x z.1,x z.2)

def onPair (π : P n) : Equiv.Perm (Edge n) := Equiv.prodCongr π π

omit [Fact p.Prime] in
lemma valid_perm (π : P n) (l : Fin n → L p) (z : Edge n) :
    valid (perm π l) z ↔ valid l (onPair π z) := by
  have e : Function.Injective (perm π l) ↔ Function.Injective l :=
    ⟨fun h => fun i j q => by
      have t := h (a₁ := π.symm i) (a₂ := π.symm j) (by simpa [perm] using q)
      exact π.symm.injective t,fun h => h.comp π.injective⟩
  have r : (∀ i, perm π l i ≠ none) ↔ ∀ i, l i ≠ none :=
    (π.surjective.forall (p := fun i => l i ≠ none)).symm
  simp only [valid,e,r,onPair,Equiv.prodCongr_apply,Prod.map,π.injective.eq_iff]
  rfl

omit [Fact p.Prime] in
lemma valid_shift (h : ZMod p) (l : Fin n → L p) (z : Edge n) :
    valid (shift h ∘ l) z ↔ valid l z := by
  have e : Function.Injective (shift h ∘ l) ↔ Function.Injective l :=
    ⟨fun q _ _ t => q (congrArg (shift h) t),fun q => (shift h).injective.comp q⟩
  simp only [valid,e,Function.comp_apply,ne_eq,shift_eq,(shift h).injective.eq_iff]

lemma priority_perm (π : P n) (x : Fin n → X p) (z : Edge n) :
    D.priority (perm π x) z = D.priority x (onPair π z) := by
  have q : (D.model p).labels (perm π x) = perm π ((D.model p).labels x) := rfl
  simp only [priority,q,score_perm,onPair,Equiv.prodCongr_apply,Prod.map,π.injective.eq_iff]
  rfl

lemma moved_labels (g : X p ≃ᵐ X p) (h : g ∈ D.group p) :
    ∃ k, ∀ x : Fin n → X p,
      (D.model p).labels (g ∘ x) = shift k ∘ (D.model p).labels x := by
  obtain ⟨k,_,⟨z,rfl⟩,rfl⟩ := h
  exact ⟨k,fun _ => rfl⟩

lemma valid_move (g : X p ≃ᵐ X p) (h : g ∈ D.group p)
    (x : Fin n → X p) (z : Edge n) :
    valid ((D.model p).labels (g ∘ x)) z ↔ valid ((D.model p).labels x) z := by
  obtain ⟨k,q⟩ := D.moved_labels (n := n) _ h
  rw [q,valid_shift]

lemma priority_move (g : X p ≃ᵐ X p) (h : g ∈ D.group p) (x : Fin n → X p) (z : Edge n)
    (e : valid ((D.model p).labels x) z) :
    D.priority (g ∘ x) z = D.priority x z := by
  by_cases t : z.1 = z.2
  · obtain ⟨k,q⟩ := D.moved_labels (n := n) _ h
    have u : (D.model p).labels x ≠ fun _ => none := fun r => e.1 z.1 (congrFun r _)
    rw [priority,priority,ite_eq_left t,ite_eq_left t,q,score_shift (e.2.2.mp t).2 _ u]
  obtain ⟨i,hi⟩ := Option.ne_none_iff_exists'.mp (e.1 z.1)
  rw [priority,priority,ite_eq_right t,ite_eq_right t]
  exact D.gap_same_inv (show label (x z.1) = some i from hi)
    (show label (x z.2) = some i from e.2.1.symm.trans hi) h

lemma valid_meas (z : Edge n) :
    MeasurableSet {x : Fin n → X p | valid ((D.model p).labels x) z} :=
  pattern_meas _ {l | valid l z}

lemma priority_meas (z : Edge n) : Measurable (fun x : Fin n → X p => D.priority x z) := by
  by_cases t : z.1 = z.2
  · simp only [priority,ite_eq_left t]
    exact fun B _ => pattern_meas _ {l | (score l z.1 : ℝ) ∈ B}
  simp only [priority,ite_eq_right t]
  exact (D.model p).measurable.comp ((measurable_pi_apply _).prodMk (measurable_pi_apply _))

lemma priority_ae (z w : Edge n) (t : z ≠ w) :
    ∀ᵐ x ∂iid (D.law p) n, valid ((D.model p).labels x) z →
      valid ((D.model p).labels x) w → D.priority x z ≠ D.priority x w := by
  by_cases e : z.1 = z.2
  · filter_upwards with x
    intro u v q
    have j := u.2.2.mp e
    have l := v.2.2.mpr j
    rw [priority,priority,ite_eq_left e,ite_eq_left l,Nat.cast_inj] at q
    have a := j.1 (score_eq _ _ _ q)
    exact t (Prod.ext a (e.symm.trans (a.trans l)))
  by_cases f : w.1 = w.2
  · filter_upwards with x
    exact fun u v _ => e (u.2.2.mpr (v.2.2.mp f))
  filter_upwards [D.gap_ne (p := p) e f t] with x h
  intro u _
  rw [priority,priority,ite_eq_right e,ite_eq_right f]
  exact h u.2.1

end Density
end EquivariantThinning.Tori.Late.Cycle
