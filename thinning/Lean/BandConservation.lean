module

public import ResidualSize

@[expose] public section

/-!
# Exact low-intensity conservation for the target count classes
-/
open Real Set Filter MeasureTheory
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Tori.Bands
open Counts TV

variable {a b x v : ℝ}

variable {m k : ℕ}

def mixed (m : ℕ) (a : ℝ) (k : ℕ) := (m:ℝ) * k * orbit m a 2

lemma same_pos (hm : 2 ≤ m) (ha : 0 < a) : 0 < samePairs m a :=
  div_pos (mul_pos (card_pos hm) (orbit_pos hm ha _)) (by norm_num)

lemma nonneg_mixed (hm : 2 ≤ m) (ha : 0 < a) (k : ℕ) : 0 ≤ mixed m a k :=
  mul_nonneg (mul_nonneg (card_pos hm).le (Nat.cast_nonneg _)) (orbit_pos hm ha _).le

lemma mixed_succ (m : ℕ) (a : ℝ) (k : ℕ) :
    mixed m a (k+1) = mixed m a k + 2 * samePairs m a := by
  rw [mixed,mixed,Nat.cast_succ,samePairs]
  ring

lemma conservation (hm : 2 ≤ m) (a b : ℝ) (k : ℕ) :
    mixed m a k + samePairs m a + residual a b - pois b 1 =
      pois b 0 - unassigned m a k := by
  simp only [mixed,samePairs,residual,tail,before_succ,before_zero,unassigned,pairs hm]
  rw [pair_scaled hm]
  ring

lemma unassigned_lower (hm : 2 ≤ m) (ha : 0 < a) (hk : 2*k < m) :
    exp (-U a) ≤ unassigned m a k := by
  have l : (2:ℝ)*k + 1 ≤ m := by exact_mod_cast (show 2*k+1 ≤ m by omega)
  rw [empty_sum ha.le,unassigned,pairs hm]
  refine le_add_of_nonneg_right (mul_nonneg ?_ (orbit_pos hm ha _).le)
  linarith only [mul_le_mul_of_nonneg_left l (card_pos hm).le]

lemma criterion_U (hm : 2 ≤ m) (ha : 0 < a) (hk : 2*k < m)
    (q : inequalities m a b k) : b ≤ U a := by
  have z := (unassigned_lower hm ha hk).trans q.2
  rwa [pois_zero,exp_le_exp,neg_le_neg_iff] at z

/-- The same-circle pairs fill any gap between the two residual choices. -/
lemma spread (hm : 2 ≤ m) (ha : 0 < a) (l : a ≤ 1 / m)
    (hb : 0 ≤ b) (q : inequalities m a b k) :
    ∃ x ∈ Icc 0 (samePairs m a), pois b 1 = mixed m a k + x ∨
      pois b 1 = mixed m a k + x + residual a b := by
  have p : mixed m a k ≤ pois b 1 := q.1
  by_cases y : pois b 1 ≤ mixed m a k + samePairs m a
  · exact ⟨pois b 1 - mixed m a k,⟨sub_nonneg.mpr p,by linarith only [y]⟩,Or.inl (by ring)⟩
  · have h := residual_lt hm ha l hb
    have e := conservation hm a b k
    exact ⟨pois b 1 - mixed m a k - residual a b,
      ⟨by linarith only [h,y],by linarith only [e,q.2]⟩,Or.inr (by ring)⟩

end Tori.Bands
end EquivariantThinning
