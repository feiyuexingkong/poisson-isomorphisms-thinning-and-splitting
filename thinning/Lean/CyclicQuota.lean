module

public import PrimeFrame

@[expose] public section

/-!
# Cyclically compatible quotas on all-circle lists
-/
open MeasureTheory Set Filter IIDCloud
open scoped Classical
noncomputable section
namespace EquivariantThinning.Tori.Late.Cycle
open Cube EquivariantThinning.Ordering Repair

variable {p n : ℕ} [Fact p.Prime] {S : Type*} [MeasurableSpace S]

def score (l : Fin n → L p) (i : Fin n) : ℕ :=
  (Fintype.equivFin (L p) (shift (-frame l) (l i))).val

lemma score_eq (l : Fin n → L p) (i j) (h : score l i = score l j) : l i = l j :=
  (shift (-frame l)).injective ((Fintype.equivFin (L p)).injective (Fin.ext h))

lemma score_perm (l : Fin n → L p) (π : P n) (i) :
    score (perm π l) i = score l (π i) := by rw [score,frame_perm]; rfl

lemma score_shift (hn : n < p) (l : Fin n → L p) (hl : l ≠ fun _ => none) (h : ZMod p) :
    score (shift h ∘ l) = score l := by
  funext i
  rw [score,score,frame_shift hn _ _ hl,Function.comp_apply,← shift_add,neg_add_rev,add_assoc,neg_add_cancel,add_zero]

def prescribed (s : Rows n) (l : Plain (Fin n) (none : L p)) := cheapest s (score l.val)

lemma prescribed_shift (hn : 0 < n) (np : n < p) (s : Rows n)
    (h : ZMod p) (l : Plain (Fin n) (none : L p)) :
    prescribed s (rename (shift h) (shift_none h) l) = prescribed s l := by
  have u : l.val ≠ fun _ => none := fun e => l.property ⟨0,hn⟩ (congrFun e _)
  change cheapest s (score (shift h ∘ l.val)) = _
  rw [score_shift np l.val u]
  rfl

variable {K : Kernel (L p) n} {l : Fin n → L p} {s : Rows n}
variable (e : ∀ x : Plain (Fin n) (none : L p), ∀ b, K x.val b = unitAt (prescribed s x) b)

include e in
lemma sorted_job (a : ∀ i, l i ≠ none) (j : Job n) (hj : 0 < due K l j) :
    Sorted (score l) (selectedSet j) ∧ (selectedSet j).card = s.val.card := by
  let y : Plain (Fin n) (none : L p) := ⟨perm j.1 l,fun i => a (j.1 i)⟩
  have q : j.2 = prescribed s y := by
    by_contra h
    change 0 < K y.val j.2 at hj
    rw [e,unitAt,ite_eq_right h] at hj
    exact lt_irrefl _ hj
  constructor
  · intro i hi k hk
    rw [mem_selected,q] at hi hk
    have t := cheapest_sorted s (score (perm j.1 l)) (j.1.symm i) hi (j.1.symm k) hk
    simpa only [score_perm,Equiv.apply_symm_apply] using t
  · rw [selectedSet,Finset.card_map,q]
    exact congrArg Fin.val (cheapest_size s _)

lemma selected_proper (j : Job n) : selectedSet j ≠ Finset.univ := by
  intro h
  have t := congrArg Finset.card h
  rw [selectedSet,Finset.card_map,Finset.card_univ,Fintype.card_fin] at t
  exact (Repair.size j.2).isLt.ne t

include e in
theorem ranked_choice (F : Family (L p) S) (c : ∀ i, ¬F.edge i none)
    (hn : 2 ≤ n) (l : Fin n → L p) : Flexible F K l ∨ Forced K l := by
  apply or_iff_not_imp_left.mpr
  intro h
  unfold Flexible at h
  push Not at h
  obtain ⟨j,hj,q⟩ := h
  have u : ∀ i, l i ≠ none := by
    intro k hk
    apply selected_proper j
    apply Finset.eq_univ_of_forall
    intro i
    apply q
    by_cases t : i = k
    · subst k
      have _ := Fin.nontrivial_iff_two_le.mpr hn
      obtain ⟨s,hs⟩ := exists_ne i
      exact ⟨s,hs,fun r => c _ (hk ▸ F.symm r)⟩
    exact ⟨k,Ne.symm t,fun r => c _ (hk ▸ r)⟩
  refine ⟨⟨selectedSet j,selected_proper _⟩,fun a ha => ?_⟩
  obtain ⟨o,d⟩ := sorted_job e u j hj
  obtain ⟨v,f⟩ := sorted_job e u a ha
  exact (sorted_equal F (score_eq l) o v (d.trans f.symm) q).symm

end EquivariantThinning.Tori.Late.Cycle
