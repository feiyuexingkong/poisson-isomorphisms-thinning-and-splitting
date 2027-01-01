module

public import FiniteCriterion
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# The exact crossing index

A discrete proof replaces convex interpolation. The ratio of the input
mass two steps ahead to the target mass first decreases and then increases.
The tail difference consequently has a single positive phase. This yields
a cutoff formula for V without the sum of positive parts.
-/
open Filter Real
noncomputable section
namespace FinitePoissonSplitting

variable {a b : ℝ} {i j : ℕ}

def ratio (a b : ℝ) (i : ℕ) := mass (a+b) (i+2) / mass a i

theorem ratio_pos (ha : 0 < a) (hb : 0 < b) (i : ℕ) : 0 < ratio a b i :=
  div_pos (mass_pos (add_pos ha hb) _) (mass_pos ha _)

theorem ratio_step (ha : 0 < a) (_hb : 0 < b) (i : ℕ) :
    (i+3 : ℝ) * a * ratio a b (i+1) = (i+1 : ℝ) * (a+b) * ratio a b i := by
  have m := mass_pos ha i
  have n := mass_pos ha (i+1)
  have h := mass_succ a i
  have k := mass_succ (a+b) (i+2)
  rw [Nat.cast_add, Nat.cast_ofNat, show (i:ℝ)+2+1 = i+3 by ring] at k
  rw [ratio, ratio]
  rw [show i+1+2 = i+2+1 by omega]
  field_simp
  linear_combination (a * mass a i) * k - ((a+b) * mass (a+b) (i+2)) * h

theorem ratio_rise (ha : 0 < a) (hb : 0 < b) (i : ℕ) :
    ratio a b i ≤ ratio a b (i+1) ↔ 2*a ≤ b*(i+1) := by
  rw [← mul_le_mul_iff_right₀ (show 0 < (i+3:ℝ)*a by positivity), ratio_step ha hb,
    mul_le_mul_iff_left₀ (ratio_pos ha hb i)]
  constructor <;> intro t <;> linarith

theorem ratio_to_right (ha : 0 < a) (hb : 0 < b) (h : 2*a ≤ b*(i+1))
    (ij : i ≤ j) : ratio a b i ≤ ratio a b j := by
  induction j, ij using Nat.le_induction with
  | base => exact le_rfl
  | succ j ij ih =>
    exact ih.trans ((ratio_rise ha hb j).mpr (h.trans (mul_le_mul_of_nonneg_left
      (add_le_add (Nat.cast_le.mpr ij) le_rfl) hb.le)))

theorem ratio_to_left (ha : 0 < a) (hb : 0 < b) (h : b*(i+1) < 2*a)
    (ji : j ≤ i) : ratio a b i ≤ ratio a b j := by
  have g (n : ℕ) (hn : n ≤ i) : ratio a b (n+1) < ratio a b n := by
    rw [← not_le, ratio_rise ha hb, not_le]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (add_le_add (Nat.cast_le.mpr hn) le_rfl) hb.le) h
  have e (k : ℕ) (jk : j ≤ k) (ki : k ≤ i) : ratio a b k ≤ ratio a b j := by
    induction k, jk using Nat.le_induction with
    | base => exact le_rfl
    | succ k jk ih => exact (g k (by omega)).le.trans (ih (by omega))
  exact e i ji le_rfl

theorem delta_step (a b : ℝ) (i : ℕ) :
    delta a b (i+1) = delta a b i + mass a i - mass (a+b) (i+2) := by
  rw [delta, delta, poissonTail_succ (a+b) (i+2), poissonTail_succ a i]
  ring

theorem delta_zero (ha : 0 < a) (hb : 0 < b) : delta a b 0 < 0 := by
  have h := poissonTail_succ (a+b) 0
  have q := poissonTail_succ (a+b) 1
  rw [poissonTail_zero] at h
  rw [delta, poissonTail_zero]
  norm_num at h q ⊢
  linarith [mass_pos (add_pos ha hb) 0,mass_pos (add_pos ha hb) 1]

theorem delta_future (ha : 0 < a) (hb : 0 < b) (h : 2*a ≤ b*(i+1))
    (hi : 1 < ratio a b i) (ij : i ≤ j) : 0 < delta a b j := by
  rw [delta, sub_pos, poissonTail, poissonTail]
  have p (m : ℕ) : mass a (m+j) < mass (a+b) (m+(j+2)) := by
    have q := hi.trans_le (ratio_to_right ha hb h (show i ≤ m+j by omega))
    rw [ratio, one_lt_div (mass_pos ha _), Nat.add_assoc m j 2] at q
    exact q
  exact Summable.tsum_lt_tsum (fun m => (p m).le) (p 0)
    (mass_tail_summable a j) (mass_tail_summable (a+b) (j+2))

theorem delta_preceding (ha : 0 < a) (hb : 0 < b) (h : b*(i+1) < 2*a)
    (hi : 1 < ratio a b i) : delta a b i < 0 := by
  have e (m : ℕ) (hm : m ≤ i) : delta a b m < 0 := by
    induction m with
    | zero => exact delta_zero ha hb
    | succ m ih =>
      have q := hi.trans_le (ratio_to_left ha hb h (show m ≤ i by omega))
      rw [ratio, one_lt_div (mass_pos ha _)] at q
      rw [delta_step]
      linarith [ih (by omega)]
  exact e i le_rfl

theorem delta_positive_step (ha : 0 < a) (hb : 0 < b) (hi : 0 < delta a b i) :
    0 < delta a b (i+1) := by
  by_cases h : 1 < ratio a b i
  · rcases le_or_gt (2*a) (b*(i+1)) with w|w
    · exact delta_future ha hb w h (by omega)
    · exact False.elim ((delta_preceding ha hb w h).not_ge hi.le)
  · rw [ratio, not_lt, div_le_one (mass_pos ha _)] at h
    rw [delta_step]
    linarith

structure Crossing (a b : ℝ) (h : ℕ) : Prop where
  before : ∀ i, i < h → delta a b i ≤ 0
  after : ∀ i, h ≤ i → 0 < delta a b i

theorem exists_crossing (ha : 0 < a) (hb : 0 < b) :
    ∃! h : ℕ, Crossing a b h := by
  classical
  have h := (delta_eventually_pos ha hb).exists
  have m : Crossing a b (Nat.find h) := by
    constructor
    · intro i hi
      exact le_of_not_gt (Nat.find_min h hi)
    · intro i hi
      induction i, hi using Nat.le_induction with
      | base => exact Nat.find_spec h
      | succ i _ ih => exact delta_positive_step ha hb ih
  refine ⟨_,m,fun j hj => ?_⟩
  exact le_antisymm (le_of_not_gt fun e => (m.after _ le_rfl).not_ge (hj.before _ e))
    (le_of_not_gt fun e => (hj.after _ le_rfl).not_ge (m.before _ e))

theorem delta_from (ha : 0 < a) (hb : 0 < b) (k : ℕ) :
    HasSum (fun j => delta a b (k+1+j)) (excess (a+b) (k+2) - excess a k) := by
  have h := (poissonTail_hasSum (add_pos ha hb).le (k+2)).sub (poissonTail_hasSum ha.le k)
  refine h.congr_fun fun i => ?_
  rw [delta, show k+1+i = i+k+1 by omega, show i+k+1+2 = i+(k+2)+1 by omega]

theorem Crossing.gap_eq {h : ℕ} (c : Crossing a b h) (ha : 0 < a) (hb : 0 < b) :
    let k := cutoff a b
    let r := h - (k + 1)
    D a b - V a b = excess (a+b) (k+r+2) - excess a (k+r) := by
  let k := cutoff a b
  let r := h - (k + 1)
  let f (i : ℕ) := max (delta a b (k+1+i)) 0
  have g : HasSum f (D a b - V a b) := D_sub_V ha hb
  have p : ∑ i ∈ Finset.range r, f i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have t := Finset.mem_range.mp hi
    exact max_eq_right (c.before _ (by unfold r at t; omega))
  have q : HasSum (fun i => f (i+r)) (D a b - V a b) := by
    rw [hasSum_nat_add_iff, p, add_zero]
    exact g
  refine q.unique ?_
  refine (delta_from ha hb (k+r)).congr_fun fun i => ?_
  change max (delta a b (k+1+(i+r))) 0 = delta a b (k+r+1+i)
  rw [show k+1+(i+r) = k+r+1+i by omega, max_eq_left
    (c.after _ (by unfold r; omega)).le]

theorem Crossing.V_eq {h : ℕ} (c : Crossing a b h) :
    V a b = b * exp (-b) +
      ∑ i ∈ Finset.range (h-(cutoff a b + 1)), delta a b (cutoff a b + 1 + i) := by
  let k := cutoff a b + 1
  let r := h - k
  have e (i : ℕ) (hi : i ∉ Finset.range r) : deficit a b i = 0 := by
    rw [Finset.mem_range] at hi
    change max (-delta a b (k+i)) 0 = 0
    exact max_eq_right (neg_nonpos.mpr (c.after _ (by unfold r at hi; omega)).le)
  have q : ∑ i ∈ Finset.range r, deficit a b i =
      ∑ i ∈ Finset.range r, -delta a b (k+i) := by
    exact Finset.sum_congr rfl fun i hi => max_eq_left (neg_nonneg.mpr
      (c.before _ (by have w := Finset.mem_range.mp hi; unfold r at w; omega)))
  rw [V, tsum_eq_sum e, q, Finset.sum_neg_distrib, sub_neg_eq_add]

end FinitePoissonSplitting
