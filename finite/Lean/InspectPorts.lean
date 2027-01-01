module

public import InspectClean

@[expose] public section

/-! # Active positions for a prescribed proper output -/
open MeasureTheory Set Filter Function IIDCloud PoissonGroups EquivariantThinning.Cube
open UniversalPoisson.Codes
noncomputable section
namespace FinitePoissonSplitting
namespace Roles


variable {m n j : ℕ}

def appendEnd (e : Port m n) {a : Fin n} (ha : a ∉ range e) : Port (m+1) n :=
  ⟨Fin.snoc e a, Fin.snoc_injective_iff.mpr ⟨e.injective,ha⟩⟩

lemma appendEnd_castSucc {e : Port m n} {a : Fin n} {ha : a ∉ range e} {i : Fin m} :
    appendEnd e ha i.castSucc = e i := by simp [appendEnd]

lemma appendEnd_last {e : Port m n} {a : Fin n} {ha : a ∉ range e} :
    appendEnd e ha (Fin.last m) = a := by simp [appendEnd]

def Proper (k : Slot n) := 0 < k.val ∧ k.val < n

def Clear (e : Port (m+1) n) (a : Fin (m+1)) (d : Port j n) : Prop :=
  (∀ i, d i ≠ e a) ∨
    ∃ c b : Fin (m+1), c ≠ b ∧ (∀ i, d i ≠ e c) ∧ ∀ i, d i ≠ e b

def extendPort {e : Port m n} {d : Port j n} (ad : Apart e d) (hj : 0 < j) :
    Port (m+1) n :=
  appendEnd e (a := d ⟨0,hj⟩) (by rintro ⟨i,hi⟩; exact ad _ _ hi)

lemma extendPort_skip {e : Port m n} {d : Port j n} (ad : Apart e d) (hj : 0 < j)
    (x : Tuple Seed n) : skipAt (x ∘ extendPort ad hj) (Fin.last m) = x ∘ e := by
  funext i
  simp only [skipAt,comp_apply,Fin.succAbove_last,extendPort,appendEnd_castSucc]

def stretch (h : m < n) : Port (m+1) n :=
  appendEnd (Fin.castLEEmb h.le) (a := ⟨n-1,by omega⟩)
    (by rintro ⟨i,hi⟩; have : i.val = n-1 := congrArg Fin.val hi; omega)

lemma stretch_end (h : m < n) : (stretch h (Fin.last m)).val = n-1 := by
  rw [stretch,appendEnd_last]

lemma stretch_start (h : m < n) (i : Fin m) : (stretch h i.castSucc).val = i.val := by
  rw [stretch,appendEnd_castSucc]
  rfl

def anchor (hm : 2 ≤ m) (k : Slot n) : Fin (m+1) :=
  if k.val = 1 then (⟨0,by omega⟩ : Fin m).castSucc else Fin.last m

lemma clear_left (hm : 2 ≤ m) (h : m < n) {k : Slot n} (hk : Proper k) :
    Clear (stretch h) (anchor hm k) ((initial n).port k) := by
  have last (i) : (initial n).port k i ≠ stretch h (Fin.last m) := by
    intro e
    have eq : i.val = (stretch h (Fin.last m)).val := congrArg Fin.val e
    rw [stretch_end] at eq
    have : i.val < k.val := i.isLt
    exact (Nat.not_le_of_lt this) (by unfold Proper at hk; omega)
  unfold anchor
  split
  · next h1 =>
    let b : Fin m := ⟨1,by omega⟩
    refine Or.inr ⟨b.castSucc,Fin.last m,Fin.castSucc_ne_last _,?_,last⟩
    intro i e
    have eq : i.val = (stretch h b.castSucc).val := congrArg Fin.val e
    rw [stretch_start] at eq
    have hi : i.val < k.val := i.isLt
    have : b.val = 1 := rfl
    omega
  · exact Or.inl last

lemma clear_right (hm : 2 ≤ m) (h : m < n) {k : Slot n} (hk : Proper k) :
    Clear (stretch h) (anchor hm k) ((terminal n).port k) := by
  have low (j : Fin m) (hj : j.val < k.val) (i) :
      (terminal n).port k i ≠ stretch h j.castSucc := by
    intro e
    have eq : k.val + i.val = (stretch h j.castSucc).val := congrArg Fin.val e
    rw [stretch_start] at eq
    omega
  unfold anchor
  split
  · exact Or.inl (low _ hk.1)
  · next h1 =>
    let a : Fin m := ⟨0,by omega⟩
    let b : Fin m := ⟨1,by omega⟩
    refine Or.inr ⟨a.castSucc,b.castSucc,?_,low _ hk.1,low _ ?_⟩
    · intro he
      exact Nat.zero_ne_one (congrArg Fin.val he)
    · change 1 < k.val
      unfold Proper at hk
      omega

namespace Window
variable (w : Window)

lemma fail_integral (e : Port (m+1) n) (a : Fin (m+1)) {k : ℕ} (hk : 2*k ≤ m+1)
    {d : Port j n} (h : Clear e a d) {f : Tuple Seed j → ℝ}
    (mf : Measurable f) (bf : ∀ x, ‖f x‖ ≤ 1) :
    (∫ z, w.fail a k (z ∘ e) * f (z ∘ d) ∂iid bank n) =
      w.rate^k * ∫ x, f x ∂iid bank j := by
  rw [← Correction.proj_integral d mf]
  refine w.run_integral hk (mf.comp (proj_meas d)) (fun _ => bf _) ?_
  rcases h with ha|⟨c,b,ne,hc,hb⟩
  · exact shield_one (by decide) (fun i hi => by omega)
      (Protected.of_omits (proj_omits (r := f) d ha))
  · exact shield_two ne (Protected.of_omits (proj_omits (r := f) d hc))
      (Protected.of_omits (proj_omits (r := f) d hb))

end Window

end Roles
end FinitePoissonSplitting
