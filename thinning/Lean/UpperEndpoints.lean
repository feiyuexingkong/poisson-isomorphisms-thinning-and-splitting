module

public import BandConservation

@[expose] public section

/-!
# The upper endpoints of the low-intensity bands
-/
open Real Set Filter MeasureTheory
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Tori.Bands
open Counts TV

variable {a b x v : ℝ}

variable {m k : ℕ}

def upper (m : ℕ) (a : ℝ) (k : ℕ) := -log (unassigned m a k)

lemma upper_eq (hm : 2 ≤ m) (ha : 0 < a) (hk : 2*k < m) :
    pois (upper m a k) 0 = unassigned m a k := by
  rw [pois_zero,upper,neg_neg]
  exact exp_log ((exp_pos _).trans_le (unassigned_lower hm ha hk))

lemma le_upper_iff (hm : 2 ≤ m) (ha : 0 < a) (hk : 2*k < m) :
    b ≤ upper m a k ↔ unassigned m a k ≤ pois b 0 := by
  rw [← upper_eq hm ha hk,pois_zero,pois_zero,exp_le_exp,neg_le_neg_iff]

lemma upper_le (hm : 2 ≤ m) (ha : 0 < a) (hk : 2*k < m) :
    upper m a k ≤ U a := by
  have h := unassigned_lower hm ha hk
  rwa [← upper_eq hm ha hk,pois_zero,exp_le_exp,neg_le_neg_iff] at h

lemma upper_pos (hm : 2 ≤ m) (ha : 0 < a) (l : a ≤ 1 / m) (hk : 2*k < m) :
    0 < upper m a k := by
  have w := residual_nonneg ha.le (small hm l) (le_refl 0) (U_nonneg ha.le)
  have t := conservation hm a 0 k
  have p : unassigned m a k < pois 0 0 := by
    rw [pois_one,mul_zero] at t
    linarith only [w,t,nonneg_mixed hm ha k,same_pos hm ha]
  rwa [← upper_eq hm ha hk,pois_zero,pois_zero,exp_lt_exp,neg_lt_neg_iff] at p

lemma upper_gaps (hm : 2 ≤ m) (ha : 0 < a) (l : a ≤ 1 / m) (hk : 2*k < m) :
    mixed m a k < pois (upper m a k) 1 ∧ pois (upper m a k) 1 < mixed m a (k+1) := by
  have z := (upper_pos hm ha l hk).le
  have v := conservation hm a (upper m a k) k
  rw [upper_eq hm ha hk,sub_self] at v
  rw [mixed_succ]
  constructor
  · linarith only [v,same_pos hm ha,residual_nonneg ha.le (small hm l) z (upper_le hm ha hk)]
  · linarith only [v,residual_lt hm ha l z]

lemma upper_top_iff (hm : 2 ≤ m) (ha : 0 < a) (hk : 2*k < m) :
    upper m a k = U a ↔ 2*k+1 = m := by
  have p : (m:ℝ) * (m - 1 : ℝ) / 2 - m * k = 0 ↔ 2*k+1 = m := by
    have z := card_pos hm
    rw [show (m:ℝ) * (m - 1 : ℝ) / 2 - m*k = m * ((m:ℝ) - (2*k+1)) / 2 by ring,
      div_eq_zero_iff,mul_eq_zero,sub_eq_zero]
    norm_num [z.ne']
    exact_mod_cast eq_comm
  rw [← neg_inj,← exp_eq_exp,← pois_zero (upper m a k),upper_eq hm ha hk,
    unassigned,empty_sum ha.le,pairs hm,add_eq_left,mul_eq_zero]
  simp only [p,(orbit_pos hm ha 2).ne',or_false]

end Tori.Bands
end EquivariantThinning
