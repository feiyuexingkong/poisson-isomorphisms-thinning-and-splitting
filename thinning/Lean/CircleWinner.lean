module

public import CirclePriority

@[expose] public section

/-!
# An equivariant singleton chosen by the unique least priority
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

def wins (z : Edge n) := {x : Fin n → X p | Function.Injective x ∧
  valid ((D.model p).labels x) z ∧ ∀ w, valid ((D.model p).labels x) w → w ≠ z →
    D.priority x z < D.priority x w}

lemma wins_meas (z : Edge n) : MeasurableSet (D.wins (p := p) z) := by
  let W (w : Edge n) := {x : Fin n → X p | valid ((D.model p).labels x) w → w ≠ z →
    D.priority x z < D.priority x w}
  have a (w) : MeasurableSet (W w) := by
    by_cases h : w = z
    · simp [W,h]
    have e : W w = {x | valid ((D.model p).labels x) w}ᶜ ∪
        {x : Fin n → X p | D.priority x z < D.priority x w} := by
      ext x
      simp [W,h,imp_iff_not_or]
    rw [e]
    exact (D.valid_meas w).compl.union (measurableSet_lt (D.priority_meas z) (D.priority_meas w))
  have e : D.wins (p := p) z = {x | Function.Injective x} ∩
      ({x | valid ((D.model p).labels x) z} ∩ ⋂ w, W w) := by ext; simp [wins,W]
  rw [e]
  exact measurable_injective.inter ((D.valid_meas z).inter (MeasurableSet.iInter a))

lemma wins_unique : UniqueCell (D.wins (p := p) (n := n)) := by
  intro x z w s t
  by_contra e
  exact lt_asymm (s.2.2 w t.2.1 (Ne.symm e)) (t.2.2 z s.2.1 e)

lemma wins_compare {x y : Fin n → X p} (π : Equiv.Perm (Edge n))
    (e : Function.Injective x ↔ Function.Injective y)
    (t : ∀ z, valid ((D.model p).labels x) z ↔ valid ((D.model p).labels y) (π z))
    (o : ∀ z, valid ((D.model p).labels y) (π z) → D.priority x z = D.priority y (π z))
    (z : Edge n) : x ∈ D.wins z ↔ y ∈ D.wins (π z) := by
  constructor
  · rintro ⟨i,a,b⟩
    refine ⟨e.mp i,(t _).mp a,?_⟩
    intro w v n
    obtain ⟨u,rfl⟩ := π.surjective w
    rw [← o _ ((t _).mp a),← o _ v]
    exact b u ((t _).mpr v) (fun h => n (congrArg π h))
  · rintro ⟨i,a,b⟩
    refine ⟨e.mpr i,(t _).mpr a,?_⟩
    intro w v n
    rw [o _ a,o _ ((t _).mp v)]
    exact b _ ((t _).mp v) (π.injective.ne n)

lemma wins_perm (π : P n) (x : Fin n → X p) (z) :
    perm π x ∈ D.wins z ↔ x ∈ D.wins (onPair π z) := by
  refine D.wins_compare (x := perm π x) (y := x) (onPair π) ?_
    (valid_perm π ((D.model p).labels x))
    (fun z _ => D.priority_perm _ _ _) _
  exact ⟨fun h => fun i j q => by
    have t := h (a₁ := π.symm i) (a₂ := π.symm j) (by simpa [perm] using q)
    exact π.symm.injective t,fun h => h.comp π.injective⟩

lemma wins_move (g : X p ≃ᵐ X p) (h : g ∈ D.group p) (x : Fin n → X p) (z) :
    g ∘ x ∈ D.wins z ↔ x ∈ D.wins z := by
  refine D.wins_compare (Equiv.refl _) ?_ (D.valid_move _ h x) (D.priority_move _ h x) _
  exact ⟨fun e _ _ q => e (congrArg g q),fun e => g.injective.comp e⟩

def start (z : Edge n) (x : Fin n → X p) := Pair.single (x z.1)

def pureRow (p : ℕ) [Fact p.Prime] (n : ℕ) : LabelRule (X p) n := patch D.wins start ∅

lemma pureRow_ok (p : ℕ) [Fact p.Prime] (n : ℕ) : Row (D.group p) (D.pureRow p n) := by
  refine ⟨patch_meas D.wins_unique D.wins_meas (fun z =>
    Pair.measurable_single.comp (measurable_pi_apply z.1)) _,?_,?_,?_⟩
  · intro x
    by_cases e : ∃ z, x ∈ D.wins z
    · obtain ⟨z,hz⟩ := e
      rw [pureRow,patch_on D.wins_unique _ _ hz]
      exact Finset.singleton_subset_iff.mpr ((mem_sample hz.1).mpr ⟨_,rfl⟩)
    rw [pureRow,patch_off _ _ e]
    exact empty_subset _
  · intro π x
    by_cases e : ∃ z, perm π x ∈ D.wins z
    · obtain ⟨z,hz⟩ := e
      rw [pureRow,patch_on D.wins_unique _ _ hz,
        patch_on D.wins_unique _ _ ((D.wins_perm _ _ _).mp hz)]
      rfl
    have f : ¬ ∃ z, x ∈ D.wins z := by
      rintro ⟨z,hz⟩
      obtain ⟨w,rfl⟩ := (onPair π).surjective z
      exact e ⟨_,(D.wins_perm _ _ _).mpr hz⟩
    rw [pureRow,patch_off _ _ e,patch_off _ _ f]
  intro g h x
  by_cases e : ∃ z, x ∈ D.wins z
  · obtain ⟨z,hz⟩ := e
    rw [pureRow,patch_on D.wins_unique _ _ ((D.wins_move g h _ _).mpr hz),
      patch_on D.wins_unique _ _ hz]
    exact (Pair.move_single _ _).symm
  have f : ¬ ∃ z, g ∘ x ∈ D.wins z := by simpa only [D.wins_move _ h] using e
  rw [pureRow,patch_off _ _ f,patch_off _ _ e,move_empty]

def pureChoice (p : ℕ) [Fact p.Prime] := assemble (D.pureRow p)

theorem pureChoice_ok (p : ℕ) [Fact p.Prime] : Thinning (D.group p) (D.pureChoice p) :=
  assemble_thinning (D.pureRow_ok p)

end Density
end EquivariantThinning.Tori.Late.Cycle
