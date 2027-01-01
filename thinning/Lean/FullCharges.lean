module

public import PairCharges

@[expose] public section

/-!
# Feasible singleton proportions for every row in the interval criterion
-/
open MeasureTheory Set Filter IIDCloud
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Tori
namespace CircleRows
open Rounding Bands TV Counts

variable {I : Type*} [Fintype I] {a b : ℝ}
local notation "m" => Fintype.card I

structure Schedule (a b : ℝ) (s : (I → ℕ) → I → ℝ) : Prop where
  allowed : ∀ z, Charge a b z (s z)
  total : ∀ i, HasSum (fun z => s z i) (pois b 1 / m)

variable {f : (I → ℕ) → I → ℝ}

lemma Balanced.small (r : Balanced a b f) (z : I → ℕ) (t : length z < 3) : f z = 0 := by
  funext i
  have h := Finset.single_le_sum (f := f z) (fun j _ => r.positive z j) (Finset.mem_univ i)
  rw [r.total,free_small _ _ t] at h
  exact h.antisymm (r.positive z i)

lemma Balanced.valid (r : Balanced a b f) (h : Low m a b) (z) : Charge a b z (f z) := by
  refine ⟨r.positive z,r.eligible z,r.whole z,?_⟩
  rw [r.total,free,add_sub_cancel,large]
  split
  · exact le_rfl
  · exact weight_nonneg h.pos.le _

theorem schedule (hm : 2 ≤ m) (ha : 0 < a) (l : a ≤ 1 / m)
    (hb : 0 ≤ b) (t : test m a b)
    (p : HasSum (large (I := I) 3 a) (tail (pois a) 3))
    (q : HasSum (large (I := I) 2 b) (tail (pois b) 2)) :
    ∃ s : (I → ℕ) → I → ℝ, Schedule a b s := by
  obtain ⟨k,hk,t⟩ := t
  have h : Low m a b := ⟨hm,ha,l,hb,criterion_U hm ha hk t⟩
  obtain ⟨x,hx,e⟩ := spread hm ha l hb t
  obtain ⟨T⟩ := make_tickets hm hk
  rcases e with e|e
  · refine ⟨T.pairsOnly a x,T.valid h hx,fun i => ?_⟩
    rw [e]
    exact T.columns hm a x i
  · obtain ⟨s,r⟩ := balanced_rows h p q
    refine ⟨T.pairsOnly a x + s,?_,fun i => ?_⟩
    · intro z
      rw [Pi.add_apply]
      by_cases y : length z = 2
      · rw [r.small z (by omega),add_zero]
        exact T.valid h hx _
      rw [T.pairsOnly_other _ _ y,zero_add]
      exact r.valid h _
    · rw [e,add_div]
      exact (T.columns hm a x i).add (r.columns i)

end CircleRows
end Tori
end EquivariantThinning
