module

public import Process
public import Least
public import FiniteCriterion

@[expose] public section

/-!
# Failure of the one-point test at small intensities

This gives the example a = 1.7, b = 1 by rational inequalities. Both
strict margins exceed 3/25. No numerical oracle is used.
-/
open Real MeasureTheory
noncomputable section
namespace FinitePoissonSplitting

variable {a b : ℝ}

/-- Pay for the first deficit exactly, then dominate the others by a
single expected excess. -/
theorem first_deficit_bound (ha : 0 < a) (hb : 0 < b) :
    b*exp (-b) - deficit a b 0 - excess a (cutoff a b + 1) ≤ V a b := by
  have t := deficit_summable ha hb
  have h := poissonTail_hasSum ha.le (cutoff a b + 1)
  have q : ∑' i, deficit a b (i+1) ≤ excess a (cutoff a b + 1) := by
    rw [← h.tsum_eq]
    apply Summable.tsum_le_tsum _ ((summable_nat_add_iff 1).mpr t) h.summable
    intro i
    rw [deficit, delta, show cutoff a b + 1 + (i+1) = i + (cutoff a b + 1) + 1 by omega]
    have n := poissonTail_nonneg (add_pos ha hb).le (i+(cutoff a b + 1)+1+2)
    exact max_le (by linarith) (poissonTail_nonneg ha.le _)
  rw [V,t.tsum_eq_zero_add]
  linarith

private theorem exp_one_bounds : 27182/10000 < exp 1 ∧ exp 1 < 27183/10000 := by
  have h := abs_le.mp (exp_bound (x := 1) (by norm_num) (show 0 < 10 by norm_num))
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  constructor <;> linarith

private theorem exp_17_bounds : 54739/10000 < exp (17/10) ∧ exp (17/10) < 54740/10000 := by
  have h := abs_le.mp (exp_bound (x := 17/20) (by norm_num) (show 0 < 10 by norm_num))
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  have p : 2339646/1000000 < exp (17/20) := by linarith
  have q : exp (17/20) < 2339648/1000000 := by linarith
  rw [show (17:ℝ)/10 = 17/20+17/20 by norm_num,exp_add]
  constructor <;> nlinarith [exp_pos (17/20)]

theorem counter_cutoff : cutoff (17/10) 1 = 2 := by
  have h : cutoff (17/10) 1 < 3 := cutoff_lt (by norm_num) (by norm_num) (by norm_num)
  have z : 2 ≤ cutoff (17/10) 1 := by
    by_contra! w
    have v := mass_gt (by norm_num : 0 < (17:ℝ)/10) zero_lt_one w
    rw [mass,mass,neg_add,exp_add,exp_neg (1:ℝ)] at v
    have t := exp_pos (-(17/10))
    have s := exp_one_bounds
    norm_num [Nat.factorial] at v
    field_simp at v
    nlinarith
  omega

private theorem exp_inv_bounds :
    3678/10000 < exp (-1) ∧ exp (-1) < 3680/10000 ∧
    1826/10000 < exp (-(17/10)) ∧ exp (-(17/10)) < 1828/10000 := by
  have h := exp_one_bounds
  have f := exp_17_bounds
  rw [exp_neg,exp_neg]
  constructor
  · rw [lt_inv_comm₀ (by norm_num) (exp_pos _)]
    norm_num
    linarith
  refine ⟨?_,?_,?_⟩
  · rw [inv_lt_comm₀ (exp_pos _) (by norm_num)]
    norm_num
    linarith
  · rw [lt_inv_comm₀ (by norm_num) (exp_pos _)]
    norm_num
    linarith
  · rw [inv_lt_comm₀ (exp_pos _) (by norm_num)]
    norm_num
    linarith

theorem counter_gap : gap (17/10) 1 < -(3/25) := by
  obtain ⟨_,h,_,k⟩ := exp_inv_bounds
  have p := exp_one_bounds
  have q := exp_17_bounds
  have f : cosh (17/10) ≤ (54740/10000+1828/10000)/2 := by rw [cosh_eq]; linarith
  have g : cosh 1 ≤ (27183/10000+3680/10000)/2 := by rw [cosh_eq]; linarith
  unfold gap
  have c : 0 ≤ cosh 1 := by rw [cosh_eq]; positivity
  linarith [mul_le_mul f g c (by norm_num)]

theorem counter_V : 3/25 < V (17/10) 1 := by
  refine lt_of_lt_of_le ?_ (first_deficit_bound (by norm_num : 0 < (17:ℝ)/10) zero_lt_one)
  obtain ⟨e,f,d,g⟩ := exp_inv_bounds
  have h : exp (-(17/10+1)) ≤ 1828/10000 * (3680/10000) := by
    rw [neg_add,exp_add]
    exact mul_le_mul g.le f.le (exp_pos _).le (by norm_num)
  rw [deficit, delta, counter_cutoff, excess]
  norm_num [poissonTail_finite,mass,Finset.sum_range_succ,Nat.factorial] at h ⊢
  apply lt_sub_iff_add_lt.mpr
  apply lt_sub_iff_add_lt.mpr
  rw [add_max]
  apply max_lt <;> linarith

theorem counter_no_split {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {ν : ℕ → Measure X} [∀ i, IsProbabilityMeasure (ν i)]
    {N : X → ℕ} {A B : X → X} (h : Split μ ν N A B (17/10) 1) : False := by
  have w := (h.short_obstructions (by norm_num) (by norm_num)).2
  have q := counter_gap
  unfold gap at q
  linarith

theorem test_insufficient :
    3/25 < V (17/10) 1 ∧ gap (17/10) 1 < -(3/25) ∧ ¬ Feasible (17/10) 1 :=
  by
    refine ⟨counter_V,counter_gap,?_⟩
    intro h
    have := process_probability uniformInterval (add_pos h.1 h.2.1).le
    obtain ⟨_,_,_,s⟩ := Admits.split uniformInterval h
    exact counter_no_split s

end FinitePoissonSplitting
