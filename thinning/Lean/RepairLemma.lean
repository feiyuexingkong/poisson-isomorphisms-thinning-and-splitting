module

public import RepairSymmetry

@[expose] public section

/-!
# The finite repair lemma for arbitrary positive label weights
-/
open Set Function
open scoped Classical
noncomputable section
namespace EquivariantThinning.Tori.Late.Repair

variable {I L : Type*} [Fintype I] [Fintype L] {c : L}

variable {n : ℕ} {v : Fin n → ℝ} {w : L → ℝ} {D : Plain (Fin n) c → Rows n}

lemma baseline_of_size {s : Rows n} (t : ∀ x, size (D x) = size s)
    (u : ∀ r, uniform v r ≤ uniform v s)
    (hw : ∀ j, 0 < w j) (tw : ∑ j, w j = 1) (q : (1-w c) * 2^n ≤ 1)
    (hv : ∀ j, 0 ≤ v j) (tv : ∑ j, v j = 1) :
    Baseline w (uniform v) D := by
  refine ⟨hw,tw,fun r => div_nonneg (hv _) (Nat.cast_nonneg _),uniform_total tv,fun x => ?_⟩
  rw [uniform,t x]
  exact uniform_enough tv (hw c) q u

/-- Lemma 8.2 on ordered lists. The score identity is tested against
every function of the unordered retained list. -/
theorem repair (hn : 0 < n) (hw : ∀ j, 0 < w j) (tw : ∑ j, w j = 1)
    (q : (1-w c) * 2^n ≤ 1) (hv : ∀ j, 0 ≤ v j) (tv : ∑ j, v j = 1) :
    ∃ s : Rows n, ∀ D : Plain (Fin n) c → Rows n, (∀ x, size (D x) = size s) →
      ∃ K : (Fin n → L) → Rows n → ℝ,
        (∀ y b, 0 ≤ K y b) ∧ (∀ y, ∑ b, K y b = 1) ∧
        (∀ x : Plain (Fin n) c, ∀ b, K x.val b = unitAt (D x) b) ∧
        (∀ V, Observes V → (∑ y, mass w y * ∑ r, K y r * V y r) =
          ∑ y, mass w y * ∑ r, uniform v r * V y r) ∧
        (∀ (e : L ≃ L) (ec : e c = c), (∀ j, w (e j) = w j) →
          (∀ x, D (rename e ec x) = D x) → ∀ y b, K (e ∘ y) b = K y b) ∧
        (Nontrivial (Fin n) → ∀ b, K (fun _ => c) b = uniform v b) := by
  obtain ⟨s,u⟩ := uniform_max v hn
  refine ⟨s,fun D t => ?_⟩
  have h := baseline_of_size t u hw tw q hv tv
  refine ⟨_,h.nonnegative,h.normalized_row,h.pure,fun _ r => ?_,
    (fun e ec ew ed => repaired_rename e ec ew ed _),fun _ => all_center w _ D hw⟩
  have e : @Pi.instFintype (Fin n) (fun _ => L) (fun _ _ => Classical.propDecidable _) inferInstance
      (fun _ => inferInstance) = (inferInstance : Fintype (Fin n → L)) := Subsingleton.elim _ _
  have z := h.repair r
  rw [e] at z
  exact z

end EquivariantThinning.Tori.Late.Repair
