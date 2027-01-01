module

public import Unrestricted
public import Mathlib.Probability.Distributions.Poisson.Basic

@[expose] public section

/-!
# Poisson thinning and the criterion for preserving every feasible pair

The necessity witness uses means 1 and 1 - log 2. Its unrestricted
feasibility is proved directly from tail comparisons, without invoking an
external thinning theorem.
-/
open MeasureTheory Filter Set IIDCloud Real ProbabilityTheory
open scoped NNReal
noncomputable section
namespace EquivariantThinning
open Counts

def pois (a : ℝ) (n : ℕ) := Real.exp (-a) * a ^ n / n.factorial

theorem pois_law {a : ℝ} (ha : 0 ≤ a) : Law (pois a) := by
  refine ⟨fun n => ?_,hasSum_one_poissonMeasure ⟨a,ha⟩⟩
  unfold pois
  positivity

lemma pois_singleton (a : ℝ≥0) (n : ℕ) :
    pois a n = (poissonMeasure a).real {n} := (poissonMeasure_real_singleton a n).symm

@[simp] lemma pois_zero (a : ℝ) : pois a 0 = exp (-a) := by simp [pois]
@[simp] lemma pois_one (a : ℝ) : pois a 1 = exp (-a) * a := by simp [pois]
lemma pois_two (a : ℝ) : pois a 2 = exp (-a) * a^2 / 2 := by
  norm_num [pois,Nat.factorial]

namespace Witness

def m := 1 - Real.log 2

lemma positive : 0 < m := by
  have h := Real.log_lt_sub_one_of_pos (show (0:ℝ) < 2 by norm_num) (by norm_num)
  unfold m
  linarith

lemma bound : m < 2 / 5 := by
  have e : log (2:ℝ) = log (5/4) + log (6/5) + log (4/3) := by
    rw [← Real.log_mul (by norm_num : (5:ℝ)/4 ≠ 0) (by norm_num : (6:ℝ)/5 ≠ 0),
      ← Real.log_mul (by norm_num) (by norm_num : (4:ℝ)/3 ≠ 0)]
    norm_num
  unfold m
  rw [e]
  linarith [Real.one_sub_inv_le_log_of_pos (show 0 < (5:ℝ)/4 by norm_num),
    Real.one_sub_inv_le_log_of_pos (show 0 < (6:ℝ)/5 by norm_num),
    Real.one_sub_inv_le_log_of_pos (show 0 < (4:ℝ)/3 by norm_num)]

lemma smaller : m < 1 := by linarith [bound]

lemma mass : exp (-m) = exp (-1) * 2 := by
  rw [show -m = -1 + log 2 by unfold m; ring,exp_add,exp_log (by norm_num)]

lemma one_excess : pois m 1 < pois 1 1 := by
  rw [pois_one,pois_one,mass,mul_one,mul_assoc]
  exact mul_lt_of_lt_one_right (exp_pos _) (by linarith [bound])

lemma two_excess : pois m 2 < pois 1 2 := by
  rw [pois_two,pois_two,mass,one_pow,mul_one,mul_assoc]
  apply div_lt_div_of_pos_right _ (by norm_num)
  apply mul_lt_of_lt_one_right (exp_pos _)
  nlinarith [positive,bound]

lemma empty_tight : pois 1 0 + excess (pois 1) (pois m) 1 = pois m 0 := by
  rw [excess,ite_eq_left one_excess,pois_zero,pois_one,pois_zero,mass]
  ring

lemma ratio (n : ℕ) (hn : 2 ≤ n) : 2 * m^n * (n + 1 : ℝ) ≤ 1 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num; nlinarith [positive,bound]
  | succ n _ ih =>
    have h : m * ((n:ℝ) + 1 + 1) ≤ (n:ℝ) + 1 := by
      nlinarith [bound, Nat.cast_nonneg (α := ℝ) n]
    rw [pow_succ,Nat.cast_succ]
    have h0 := positive
    calc
      _ = 2 * m^n * (m * ((n : ℝ)+1+1)) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2 * m^n)).trans ih

lemma shifted {n : ℕ} (hn : 2 ≤ n) : pois m n ≤ pois 1 (n+1) := by
  have p : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  rw [pois,pois,mass,one_pow,mul_one,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,
    div_le_div_iff₀ p (by positivity)]
  calc
    _ = (exp (-1) * n.factorial) * (2 * m ^ n * (n+1 : ℝ)) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (ratio n hn)

lemma cdf_shift (j : ℕ) (hj : 1 ≤ j) :
    before (pois 1) (j+1+1) ≤ before (pois m) (j+1) := by
  have p := (hasSum_nat_add_iff' (j+1+1)).mpr (pois_law (a := 1) zero_le_one).total
  have q := (hasSum_nat_add_iff' (j+1)).mpr (pois_law positive.le).total
  have e (n : ℕ) : pois m (n+(j+1)) ≤ pois 1 (n+(j+1+1)) := shifted (by omega)
  have le := hasSum_le e q p
  unfold before
  linarith

theorem unrestricted : Criterion (pois 1) (pois m) 0 := by
  constructor
  · intro j hj
    have e := cdf_shift j hj
    rw [before_succ _ (j+1)] at e
    unfold excess
    split
    · exact e
    · linarith [(pois_law (a := 1) zero_le_one).nonneg (j+1)]
  · rw [zero_mul,add_zero,empty_tight]

end Witness

variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
variable {ν : Measure S} [IsProbabilityMeasure ν] [NullSingletonClass ν]
variable {G : Set (S ≃ᵐ S)}

def Universal (ν : Measure S) (G : Set (S ≃ᵐ S)) :=
  ∀ a b : ℝ, 0 < b → b < a → Feasible ν ∅ (pois a) (pois b) → Feasible ν G (pois a) (pois b)

/-- The necessity direction of Corollary 2.2 does not use (D). -/
theorem universal_necessary (h : Universal ν G) : tau ν G = 0 := by
  have hp := pois_law (a := 1) zero_le_one
  have hq := pois_law Witness.positive.le
  have f : Feasible ν ∅ (pois 1) (pois Witness.m) :=
    (unrestricted_iff hp hq).mpr Witness.unrestricted
  obtain ⟨T,ht,e⟩ := h _ _ Witness.positive Witness.smaller f
  have c := (thinning_necessary hp hq ht e).empty
  rw [Witness.empty_tight,excess,ite_eq_left Witness.two_excess] at c
  have p : 0 < pois 1 2 := by rw [pois_two]; positivity
  refine le_antisymm ?_ (tau_unit ν G).1
  by_contra! t
  linarith [mul_pos t p]

/-- Corollary 2.2. -/
theorem universal_iff (hG : ∀ g ∈ G, MeasurePreserving g ν ν) (hd : PairStatistic ν G) :
    Universal ν G ↔ tau ν G = 0 := by
  refine ⟨universal_necessary,fun ht a b hb ba => ?_⟩
  exact (all_laws_of_tau_zero hG hd ht (pois_law (hb.trans ba).le) (pois_law hb.le)).mpr

/-- A criterion with total pair obstruction, applicable to the sphere examples. -/
theorem poisson_swap_iff (hG : ∀ g ∈ G, MeasurePreserving g ν ν)
    (hd : PairStatistic ν G)
    (hs : ∀ x y : S, x ≠ y → ∃ g ∈ G, g x = y ∧ g y = x)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Feasible ν G (pois a) (pois b) ↔ Criterion (pois a) (pois b) 1 := by
  rw [Feasible,thinning_iff hG hd (pois_law ha) (pois_law hb),tau_of_swap ν hs]

end EquivariantThinning
