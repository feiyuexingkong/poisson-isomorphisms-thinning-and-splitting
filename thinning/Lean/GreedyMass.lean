module

public import TailGaps

@[expose] public section

/-!
# Approaching a target from below by subsums

A finite greedy construction gives an error bounded by the remaining
tail. If the target lies in a gap, choose the whole following tail.
-/
open Set Filter
open scoped Topology
noncomputable section
namespace EquivariantThinning
namespace Label
namespace Tail

variable {ε η : ℝ} (t : Tail ε η) {α x : ℝ} {i : ℕ}

theorem greedy (a : 0 ≤ α) (b : α ≤ 1) (n : ℕ)
    (gap : ∀ j ≥ i, α ≤ t.R (j+1) / t.w j)
    (l : 0 ≤ x) (u : x ≤ t.R i) :
    ∃ A ⊆ Ici i, part t.w A ≤ x ∧ α*x ≤ part t.w A + t.R (n+i) := by
  induction n generalizing i x with
  | zero =>
    refine ⟨∅,empty_subset _,?_,?_⟩
    · simpa [part] using l
    · simpa [part] using (mul_le_of_le_one_left l b).trans u
  | succ n ih =>
    rw [show n+1+i = n+(i+1) by omega]
    have h (j) (hj : i+1 ≤ j) := gap j (by omega)
    rcases le_or_gt x (t.R (i+1)) with e|e
    · obtain ⟨A,hA,p,q⟩ := ih h l e
      exact ⟨A,hA.trans (Ici_subset_Ici.mpr (by omega)),p,q⟩
    rcases le_or_gt x (t.w i) with f|f
    · refine ⟨Ici (i+1),Ici_subset_Ici.mpr (by omega),?_,?_⟩
      · rw [t.part_after]; exact e.le
      · rw [t.part_after]
        exact ((mul_le_mul_of_nonneg_left f a).trans ((le_div_iff₀ (t.pos i)).mp
          (gap i le_rfl))).trans (le_add_of_nonneg_right (t.rem _).le)
    have r : x - t.w i ≤ t.R (i+1) := by linarith only [u,t.split i]
    obtain ⟨A,hA,p,q⟩ := ih h (sub_nonneg.mpr f.le) r
    have no : i ∉ A := fun k => (show i ∉ Ici (i+1) by simp) (hA k)
    refine ⟨insert i A,insert_subset (mem_Ici.mpr le_rfl)
      (hA.trans (Ici_subset_Ici.mpr (by omega))),?_,?_⟩
    · rw [t.part_insert no]
      linarith only [p]
    · rw [t.part_insert no]
      linarith only [q,mul_le_of_le_one_left (t.pos i).le b]

theorem lower (a : 0 ≤ α) (b : α ≤ 1)
    (gap : ∀ j ≥ i, α ≤ t.R (j+1) / t.w j)
    (l : 0 ≤ x) (u : x ≤ t.R i)
    {z : ℝ} (hz : ∀ A, part t.w A ≤ x → part t.w A ≤ z) : α*x ≤ z := by
  have h := (t.to_zero.comp (tendsto_add_atTop_nat i)).const_add z
  rw [add_zero] at h
  refine ge_of_tendsto' h (fun n => ?_)
  obtain ⟨A,_,p,q⟩ := t.greedy a b n gap l u
  exact q.trans (add_le_add (hz A p) le_rfl)

end Tail
end Label
end EquivariantThinning
