module

public import LayerDegrees

@[expose] public section

/-!
# Reserving disjoint two-label extensions of supports
-/
open Set Function
open scoped Classical
noncomputable section
namespace EquivariantThinning.Tori.Rounding

variable {I X : Type*} [Fintype I] [Fintype X]

local notation "m" => Fintype.card I

def quota (M r : ℕ) := (M-r).choose 2 / (r+2).choose 2

structure Extra (I : Type*) [Fintype I] (r : ℕ) where
  pick : Layer I r → Fin (quota (Fintype.card I) r) → Layer I (r+2)
  contains : ∀ s i, s.val ⊆ (pick s i).val
  unique : ∀ s i t k, pick s i = pick t k → s = t ∧ i = k

theorem extra (I : Type*) [Fintype I] (r : ℕ) : Nonempty (Extra I r) := by
  by_cases t : r+2 ≤ Fintype.card I
  · let d := quota (Fintype.card I) r
    have l (s : Layer I r) (u : Layer I (r+2)) : 0 ≤ offer (r+2) d s u := by
      unfold offer
      split <;> positivity
    have a (s : Layer I r) (u : Layer I (r+2)) : 0 < offer (r+2) d s u → s.val ⊆ u.val := by
      intro h
      by_contra v
      simp [offer,v] at h
    have g (u : Layer I (r+2)) : (∑ s : Layer I r, offer (r+2) d s u) ≤ 1 := by
      have e : (r+2).choose r = (r+2).choose 2 := by
        simpa using (Nat.choose_symm (by omega : 2 ≤ r+2))
      have p := (Nat.cast_pos (α := ℝ)).mpr (Nat.choose_pos (by omega : 2 ≤ Fintype.card I-r))
      rw [offer_load,e,Nat.add_sub_cancel_left,← mul_div_assoc,div_le_one p,mul_comm]
      exact_mod_cast Nat.div_mul_le_self ((Fintype.card I-r).choose 2) ((r+2).choose 2)
    obtain ⟨f,u,h⟩ := subset_demands (fun s : Layer I r => s.val) (fun _ => d)
      (offer (r+2) d) l a (offer_sum _ (by omega) t) g
    exact ⟨fun s i => f ⟨s,i⟩,fun s i => h ⟨s,i⟩,fun s i y k eq =>
      ⟨congrArg Sigma.fst (u eq),congrArg (fun q : Σ _ : Layer I r, Fin d => q.2) (u eq)⟩⟩
  have h : quota (Fintype.card I) r = 0 := by
    rw [quota,Nat.choose_eq_zero_of_lt (by omega : Fintype.card I-r < 2),Nat.zero_div]
  have v : ∀ i : Fin (quota (Fintype.card I) r), False := fun i => by have := i.isLt; omega
  exact ⟨fun _ i => (v i).elim,fun _ i => (v i).elim,fun _ i => (v i).elim⟩

end EquivariantThinning.Tori.Rounding
