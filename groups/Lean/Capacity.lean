module

public import SixMoves

@[expose] public section

/-!
# Capacity for all finite moves

The axis bound uses only monotonicity and a one-step induction. There
are at most m positive source terms for fixed i, each at most the last
one. The factor m is affordable already at i=0, and the capacity ratio
does not decrease as i increases.
-/

open Real FinitePoissonSplitting

noncomputable section
namespace PoissonGroups

structure Adequate (a b : ℝ) (m : ℕ) : Prop extends Scale a b where
  order : b ≤ a
  large : (m:ℝ) * (m+2) ≤ b
  cutoff : 2 ≤ m

variable {a b : ℝ} {m : ℕ}

lemma adequate_of_sqrt (hm : 2 ≤ m) (ho : b ≤ a) (hs : 3 * √a ≤ b)
    (hl : (m:ℝ) * (m+2) ≤ b) : Adequate a b m := by
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hb : 0 < b := by nlinarith
  have ha := hb.trans_le ho
  have hg : 9 * a ≤ b^2 := by nlinarith [Real.sq_sqrt ha.le,Real.sqrt_nonneg a]
  have nine : 9 ≤ b := by nlinarith
  exact ⟨⟨nine.trans ho,nine,hg⟩,ho,hl,hm⟩

lemma term_le_term {c d : ℝ} (hc : 0 ≤ c) (hle : c ≤ d) (k : ℕ) :
    expTerm c k ≤ expTerm d k :=
  div_le_div_of_nonneg_right (pow_le_pow_left₀ hc hle k) (by positivity)

lemma wt_nonneg (ha : 0 ≤ a) (hb : 0 ≤ b) (m i j : ℕ) : 0 ≤ wt a b m i j := by
  unfold wt
  split
  · exact mul_nonneg (expTerm_nonneg ha _) (expTerm_nonneg hb _)
  · exact le_rfl

namespace Adequate

variable (h : Adequate a b m)
include h

lemma two : 2 * ((m:ℝ)+1) ≤ b := by
  have hm : (2:ℝ) ≤ m := by exact_mod_cast h.cutoff
  nlinarith [h.large]

lemma term_grows {i : ℕ} (hi : i ≤ m) : 2 * expTerm b i ≤ expTerm b (i+1) := by
  have c : (i:ℝ) ≤ m := by exact_mod_cast hi
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < (i:ℝ)+1)).mp
  rw [expTerm_succ,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith [h.two]) (expTerm_pos h.dpos _).le

lemma term_mono {i j : ℕ} (hij : i ≤ j) (hj : j ≤ m+1) :
    expTerm b i ≤ expTerm b j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    have p := expTerm_pos h.dpos j
    exact (ih (by omega)).trans ((by linarith : expTerm b j ≤ 2 * expTerm b j).trans
      (h.term_grows (by omega)))

lemma h_power {i : ℕ} (hi : i ≤ m+1) : 2^i ≤ expTerm b (m+1) := by
  have p (n : ℕ) (hn : n ≤ m+1) : 2^n ≤ expTerm b n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      have a := h.term_grows (i := n) (by omega)
      nlinarith [ih (by omega)]
  exact (p i hi).trans (h.term_mono hi le_rfl)

lemma row_capacity {i : ℕ} (hi : i ≤ m) :
    expTerm (a+b) i ≤ expTerm a i * expTerm b (m+1) := by
  have hp := h.cpos
  calc
    _ ≤ expTerm (a*2) i := term_le_term (add_pos h.cpos h.dpos).le
      (by linarith [h.order]) i
    _ = expTerm a i * 2^i := by unfold expTerm; rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h.h_power (by omega)) (expTerm_pos hp _).le

lemma axis_capacity (i j : ℕ) (hij : i+j=m) :
    m * expTerm a i * expTerm b j ≤ expTerm a (i+(m+1)) := by
  have ha := h.cpos
  have hb := h.dpos
  induction i generalizing j with
  | zero =>
    have : j = m := by omega
    subst j
    simp only [expTerm_zero,mul_one,zero_add]
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < (m:ℝ)+1)).mp
    rw [expTerm_succ,← mul_assoc]
    exact mul_le_mul (by nlinarith [h.large,h.order]) (term_le_term hb.le h.order _)
      (expTerm_pos hb _).le ha.le
  | succ i ih =>
    have prev := ih (j+1) (by omega)
    let k := i+(m+1)
    rw [show i+1+(m+1) = k+1 by unfold k; omega]
    have hk : (k:ℝ)+1 ≤ ((i:ℝ)+1) * (m+2) := by
      dsimp [k]
      push_cast
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) (Nat.cast_nonneg (α := ℝ) m)]
    have hj : (j:ℝ)+1 ≤ m := by exact_mod_cast (by omega : j+1 ≤ m)
    have le : ((k:ℝ)+1) * (j+1) ≤ ((i:ℝ)+1) * b := by
      calc
        _ ≤ (((i:ℝ)+1)*(m+2))*m := mul_le_mul hk hj (by positivity) (by positivity)
        _ = ((i:ℝ)+1)*(m*(m+2)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h.large (by positivity)
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < ((k:ℝ)+1) * (i+1) * b)).mp
    calc
      _ = ((k:ℝ)+1) * m * (((i:ℝ)+1) * expTerm a (i+1)) * (b * expTerm b j) := by ring
      _ = (((k:ℝ)+1) * (j+1)) * (a * (m * expTerm a i * expTerm b (j+1))) := by
          rw [expTerm_succ,← expTerm_succ b j]
          ring
      _ ≤ (((i:ℝ)+1) * b) * (a * expTerm a k) := mul_le_mul le
          (mul_le_mul_of_nonneg_left prev ha.le)
          (by have := expTerm_pos ha i; have := expTerm_pos hb (j+1); positivity)
          (by positivity)
      _ = _ := by rw [← expTerm_succ a k]; ring

lemma columns (x : ℕ) :
    ∑ i ∈ Finset.range (m+1), wt a b m i (x-i) ≤ expTerm a x * expTerm b (m+1) := by
  by_cases hx : x ≤ m
  · refine le_trans ?_ (h.row_capacity hx)
    rw [← expTerm_add]
    have eq : ∑ i ∈ Finset.range (m+1), wt a b m i (x-i) =
        ∑ i ∈ Finset.range (x+1), wt a b m i (x-i) := by
      symm
      refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
      intro i _ hin
      have hi : x-i = 0 := by simp only [Finset.mem_range] at hin; omega
      simp [wt,hi]
    rw [eq]
    apply Finset.sum_le_sum
    intro i _
    unfold wt
    split
    · exact le_rfl
    · exact mul_nonneg (expTerm_pos h.cpos _).le (expTerm_pos h.dpos _).le
  rw [Finset.sum_eq_zero (fun i _ => show wt a b m i (x-i) = 0 from ite_eq_right (by omega))]
  exact mul_nonneg (expTerm_pos h.cpos _).le (expTerm_pos h.dpos _).le

lemma rows (i : ℕ) :
    ∑ j ∈ Finset.range (m+1), wt a b m i j ≤ expTerm a (i+(m+1)) := by
  by_cases hi : i ≤ m
  · refine le_trans ?_ (h.axis_capacity i (m-i) (by omega))
    rw [Finset.sum_range_succ',show wt a b m i 0 = 0 by simp [wt],add_zero]
    calc
      _ ≤ ∑ _ ∈ Finset.range m, expTerm a i * expTerm b (m-i) := by
        apply Finset.sum_le_sum
        intro j _
        unfold wt
        split
        · exact mul_le_mul_of_nonneg_left (h.term_mono (by omega) (by omega))
            (expTerm_pos h.cpos _).le
        · exact mul_nonneg (expTerm_pos h.cpos _).le (expTerm_pos h.dpos _).le
      _ = _ := by simp [mul_assoc]
  rw [Finset.sum_eq_zero (fun j _ => show wt a b m i j = 0 from ite_eq_right (by omega))]
  exact (expTerm_pos h.cpos _).le

end Adequate
end PoissonGroups
