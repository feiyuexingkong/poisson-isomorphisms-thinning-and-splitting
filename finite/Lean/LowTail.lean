module

public import LowLayout

@[expose] public section

/-! # A finite set of inequalities to control the infinite tail -/
open Real PoissonGroups
noncomputable section
namespace FinitePoissonSplitting
namespace Minimum
open Arms

def major (l : ℝ) (k : ℕ) := (3/2) * expTerm l k

variable {l a b : ℝ} {n i k : ℕ}

lemma geometric (hl : 0 < l) (hu : l ≤ 3) (hk : 8 ≤ k) : expTail l k ≤ major l k := by
  have h : (9:ℝ) * expTail l (k+1) ≤ l * expTail l k := by
    rw [expTail,expTail,← tsum_mul_left,← tsum_mul_left]
    refine (((summable_nat_add_iff (k+1)).mpr (expTerm_summable l)).mul_left
      (9:ℝ)).tsum_le_tsum ?_
      (((summable_nat_add_iff k).mpr (expTerm_summable l)).mul_left l)
    intro j
    rw [← expTerm_succ l (j+k),Nat.add_assoc]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show 9 ≤ j+k+1 by omega)) (expTerm_nonneg hl.le _)
  unfold major
  linarith [expTail_step l k,mul_le_mul_of_nonneg_right hu (expTail_nonneg hl.le k)]

lemma recur_Q (a b : ℝ) (i : ℕ) : ((i:ℝ)+1)*Q a b (i+1) = a*Q a b i := by
  rw [Q,Q,mul_left_comm,expTerm_succ,mul_left_comm]

lemma recur_P (a b : ℝ) (i : ℕ) : ((i:ℝ)+1)*P a b (i+1) = (a+b)*P a b i :=
  expTerm_succ _ _

lemma recur_major (l : ℝ) (m : ℕ) :
    (((m:ℝ)+1)*(m+2))*major l (m+2) = l^2*major l m := by
  have t := expTerm_succ l (m+1)
  rw [Nat.cast_succ,add_assoc] at t
  norm_num at t
  unfold major
  linear_combination (3/2)*((m:ℝ)+1)*t + (3/2)*l*expTerm_succ l m

lemma major_step (hl : 0 < l) (hu : l ≤ 3) (ha : 1 ≤ a) (hi : 5 ≤ i)
    (hk : 2*i ≤ k+2) (h : major l k ≤ Q a b i) :
    major l (k+2) ≤ Q a b (i+1) := by
  have v : (5:ℝ) ≤ i := by exact_mod_cast hi
  have u : 2*(i:ℝ) ≤ k+2 := by exact_mod_cast hk
  have w : ((i:ℝ)+1)*l^2 ≤ (((k:ℝ)+1)*(k+2))*a := by
    calc
      _ ≤ ((i:ℝ)+1)*9 := by gcongr; nlinarith
      _ ≤ (2*(i:ℝ)-1)*(2*(i:ℝ)) := by nlinarith
      _ ≤ ((k:ℝ)+1)*(k+2) := by gcongr; linarith
      _ ≤ _ := le_mul_of_one_le_right (by positivity) ha
  apply le_of_mul_le_mul_left _ (show 0 < (((k:ℝ)+1)*(k+2))*((i:ℝ)+1) by positivity)
  have q : 0 ≤ Q a b i := mul_nonneg (exp_pos _).le (expTerm_nonneg (by linarith) _)
  rw [mul_right_comm,recur_major,mul_comm _ ((i:ℝ)+1),← mul_assoc,
    mul_assoc _ _ (Q _ _ _),recur_Q,← mul_assoc _ a _]
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans (mul_le_mul_of_nonneg_right w q)

lemma ends_step (ha : 1 ≤ a) (hb : 1 ≤ b) (hu : a+b ≤ 3) (hi : 5 ≤ i)
    (h : Q a b i + Q b a i ≤ P a b (i+1)) :
    Q a b (i+1) + Q b a (i+1) ≤ P a b (i+2) := by
  have v : (5:ℝ) ≤ i := by exact_mod_cast hi
  have qa : 0 ≤ Q a b i := mul_nonneg (exp_pos _).le (expTerm_nonneg (by linarith) _)
  have qb : 0 ≤ Q b a i := mul_nonneg (exp_pos _).le (expTerm_nonneg (by linarith) _)
  have u : ((i:ℝ)+2)*a ≤ ((i:ℝ)+1)*(a+b) := by nlinarith
  have w : ((i:ℝ)+2)*b ≤ ((i:ℝ)+1)*(a+b) := by nlinarith
  have t := recur_P a b (i+1)
  rw [Nat.cast_succ,add_assoc] at t
  norm_num at t
  apply le_of_mul_le_mul_left _ (show 0 < ((i:ℝ)+2)*((i:ℝ)+1) by positivity)
  rw [mul_assoc,mul_add, recur_Q,recur_Q,mul_right_comm _ _ (P _ _ _),t]
  linarith [mul_le_mul_of_nonneg_right u qa,mul_le_mul_of_nonneg_right w qb,
    mul_le_mul_of_nonneg_left h (show 0 ≤ ((i:ℝ)+1)*(a+b) by
      have : 0 ≤ a+b := by linarith
      positivity)]

lemma parent_h (i : ℕ) (n : ℕ) (_ : L.cut < n) (e : L.h n = i) :
    2*i-2 ≤ n := by
  simp only [L,h] at e
  split at e <;> omega

lemma parent_g (i : ℕ) (n : ℕ) (_ : L.cut < n) (e : L.g n = i) : 2*i ≤ n := by
  simp only [L,g,h] at e
  split at e <;> omega

structure Regular (a b : ℝ) : Prop where
  ha : 1 ≤ a
  hb : 1 ≤ b
  hu : a+b ≤ 3
  start : Q a b 5 + Q b a 5 ≤ P a b 6
  odd : major (a+b) 8 ≤ Q a b 5
  even : major (a+b) 10 ≤ Q b a 5

namespace Regular

variable (r : Regular a b)
include r

theorem room : Room a b L := by
  have pa : 0 < a := by linarith [r.ha]
  have pb : 0 < b := by linarith [r.hb]
  have pl := add_pos pa pb
  refine ⟨pa,pb,?_,?_,?_⟩
  · intro i hi
    change 5 ≤ i at hi
    induction i,hi using Nat.le_induction with
    | base => exact r.start
    | succ i hi ih => exact ends_step r.ha r.hb r.hu hi ih
  · intro i hi
    change 5 ≤ i at hi
    refine (spread_bound (fun n => (expTerm_pos pl n).le) (expTerm_summable _)
      (fun _ => le_rfl) (parent_h i)).trans
      ((geometric pl r.hu (by omega)).trans ?_)
    induction i,hi using Nat.le_induction with
    | base => exact r.odd
    | succ i hi ih =>
      rw [show 2*(i+1)-2 = 2*i-2+2 by omega]
      exact major_step pl r.hu r.ha hi (by omega) ih
  · intro i hi
    change 5 ≤ i at hi
    refine (spread_bound (fun n => (expTerm_pos pl n).le) (expTerm_summable _)
      (fun _ => le_rfl) (parent_g i)).trans
      ((geometric pl r.hu (by omega)).trans ?_)
    induction i,hi using Nat.le_induction with
    | base => exact r.even
    | succ i hi ih =>
      rw [show 2*(i+1) = 2*i+2 by omega]
      exact major_step pl r.hu r.hb hi (by omega) ih

end Regular

def lower (a b : ℝ) (i : ℕ) := P a b (i+1) - Q a b i - Q b a i

def upper (a b : ℝ) (i : ℕ) :=
  lower a b i + major (a+b) (2*i-2) + major (a+b) (2*i)

theorem below (T : Plan a b L) (hi : 5 ≤ i) : lower a b i ≤ T.z (i+1) := by
  have t := T.conserve _ hi
  unfold lower
  unfold arm at t
  linarith [spread_nonneg (k := L.cut) (f := L.h) (i := i) T.nonneg,
    spread_nonneg (k := L.swap.cut) (f := L.swap.h) (i := i) T.nonneg]

theorem above (T : Plan a b L) (r : Regular a b) (hi : 5 ≤ i) : T.z (i+1) ≤ upper a b i := by
  have pl : 0 < a+b := by linarith [r.ha,r.hb]
  have s := (spread_bound T.nonneg (expTerm_summable _) T.bound (parent_h i)).trans
    (geometric pl r.hu (by omega))
  have v := (spread_bound T.nonneg (expTerm_summable _) T.bound (parent_g i)).trans
    (geometric pl r.hu (by omega))
  have t := T.conserve _ hi
  change T.z (i+1) + (Q a b i - spread L.cut L.h i T.z) +
    (Q b a i - spread L.cut L.g i T.z) = _ at t
  unfold upper lower
  linarith

end Minimum
end FinitePoissonSplitting
