module

public import ExpTerms
public import Obstructions

@[expose] public section

/-!
# Poisson tails and excesses

All formulas are in unscaled probabilities. The tail at k includes k.
-/
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace FinitePoissonSplitting

theorem mass_eq (a : ℝ) (i : ℕ) : mass a i = exp (-a) * expTerm a i := by
  rw [mass, expTerm, mul_div_assoc]

theorem mass_pos {a : ℝ} (ha : 0 < a) (i : ℕ) : 0 < mass a i := by
  rw [mass_eq]
  exact mul_pos (exp_pos _) (expTerm_pos ha i)

theorem mass_nonneg {a : ℝ} (ha : 0 ≤ a) (i : ℕ) : 0 ≤ mass a i := by
  rw [mass_eq]
  exact mul_nonneg (exp_pos _).le (expTerm_nonneg ha i)

theorem mass_succ (a : ℝ) (i : ℕ) : (i+1 : ℝ) * mass a (i+1) = a * mass a i := by
  rw [mass_eq, mass_eq, mul_left_comm, expTerm_succ, mul_left_comm]

theorem mass_hasSum (a : ℝ) : HasSum (mass a) 1 := by
  have h := (expTerm_hasSum a).mul_left (exp (-a))
  rw [← exp_add, neg_add_cancel, exp_zero] at h
  simpa only [← mass_eq] using h

theorem mass_summable (a : ℝ) : Summable (mass a) := (mass_hasSum a).summable

theorem mass_mean (a : ℝ) : HasSum (fun i : ℕ => (i:ℝ) * mass a i) a := by
  have h := (mass_hasSum a).mul_left a
  rw [mul_one] at h
  have t : HasSum (fun i : ℕ => ((i+1 : ℕ) : ℝ) * mass a (i+1)) a := by
    simpa only [Nat.cast_add, Nat.cast_one, mass_succ] using h
  simpa using (hasSum_nat_add_iff (f := fun i : ℕ => (i:ℝ) * mass a i) 1).mp t

theorem mass_add (a b : ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range (n+1), mass a i * mass b (n-i) = mass (a+b) n := by
  simp only [mass_eq, neg_add, exp_add, ← expTerm_add a b n, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

def poissonTail (a : ℝ) (k : ℕ) := ∑' i, mass a (i+k)

theorem mass_tail_summable (a : ℝ) (k : ℕ) : Summable (fun i => mass a (i+k)) :=
  (summable_nat_add_iff k).mpr (mass_summable a)

@[simp] theorem poissonTail_zero (a : ℝ) : poissonTail a 0 = 1 := by
  simpa [poissonTail] using (mass_hasSum a).tsum_eq

theorem poissonTail_finite (a : ℝ) (k : ℕ) :
    poissonTail a k = 1 - ∑ i ∈ Finset.range k, mass a i := by
  have h := (mass_summable a).sum_add_tsum_nat_add k
  rw [(mass_hasSum a).tsum_eq] at h
  exact eq_sub_of_add_eq' h

theorem poissonTail_succ (a : ℝ) (k : ℕ) :
    poissonTail a k = mass a k + poissonTail a (k+1) := by
  rw [poissonTail_finite, poissonTail_finite, Finset.sum_range_succ]
  ring

theorem poissonTail_nonneg {a : ℝ} (ha : 0 ≤ a) (k : ℕ) : 0 ≤ poissonTail a k :=
  tsum_nonneg fun _ => mass_nonneg ha _

theorem poissonTail_le_one {a : ℝ} (ha : 0 ≤ a) (k : ℕ) : poissonTail a k ≤ 1 := by
  rw [poissonTail_finite]
  exact sub_le_self _ (Finset.sum_nonneg fun _ _ => mass_nonneg ha _)

theorem poissonTail_antitone {a : ℝ} (ha : 0 ≤ a) : Antitone (poissonTail a) := by
  apply antitone_nat_of_succ_le
  intro i
  rw [poissonTail_succ a i]
  exact le_add_of_nonneg_left (mass_nonneg ha _)

theorem Counts.poissonTail_eq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {N : X → ℕ} {a : ℝ} (h : Counts μ N a)
    (hm : Measurable N) (k : ℕ) : tail μ N k = poissonTail a k := by
  let F (i : ℕ) := {x | N x = i+k}
  have d : Pairwise (Function.onFun Disjoint F) := by
    intro i j hij
    exact disjoint_left.mpr (fun _ hx hy => hij (Nat.add_right_cancel (hx.symm.trans hy)))
  have m (i : ℕ) : MeasurableSet (F i) := measurableSet_eq_fun hm measurable_const
  have e : {x | k ≤ N x} = ⋃ i, F i := by
    ext x
    simp only [mem_iUnion, F, mem_ofPred_eq]
    exact ⟨fun z => ⟨N x-k, (Nat.sub_add_cancel z).symm⟩, by rintro ⟨i, hi⟩; omega⟩
  rw [tail, e, measureReal_def, measure_iUnion d m,
      ENNReal.tsum_toReal_eq (fun _ => measure_ne_top _ _)]
  exact tsum_congr fun i => h (i+k)

/-- Expected excess above k, in a form useful for comparing two rates. -/
def excess (a : ℝ) (k : ℕ) := a * poissonTail a k - k * poissonTail a (k+1)

theorem excess_hasSum (a : ℝ) (k : ℕ) :
    HasSum (fun i : ℕ => (i+1 : ℝ) * mass a (i+k+1)) (excess a k) := by
  have h := ((mass_tail_summable a k).hasSum.mul_left a).sub
    ((mass_tail_summable a (k+1)).hasSum.mul_left (k:ℝ))
  refine h.congr_fun fun i => ?_
  rw [← mass_succ, ← Nat.add_assoc, Nat.cast_add]
  ring

theorem excess_diff (a : ℝ) (k : ℕ) :
    excess a k - excess a (k+1) = poissonTail a (k+1) := by
  unfold excess
  rw [Nat.cast_add, Nat.cast_one, poissonTail_succ a k, poissonTail_succ a (k+1)]
  linarith [mass_succ a k]

theorem excess_tendsto_zero {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (excess a) atTop (𝓝 0) := by
  have pos (k : ℕ) : 0 ≤ excess a k := by
    rw [← (excess_hasSum a k).tsum_eq]
    exact tsum_nonneg fun _ => mul_nonneg (by positivity) (mass_nonneg ha _)
  have ub (k : ℕ) : excess a k ≤ a * poissonTail a k :=
    sub_le_self _ (mul_nonneg (by positivity) (poissonTail_nonneg ha _))
  refine squeeze_zero pos ub ?_
  simpa only [mul_zero, poissonTail] using (tendsto_sum_nat_add (mass a)).const_mul a

theorem poissonTail_hasSum {a : ℝ} (ha : 0 ≤ a) (k : ℕ) :
    HasSum (fun i : ℕ => poissonTail a (i+k+1)) (excess a k) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun _ => poissonTail_nonneg ha _) _).mpr
  have e (n : ℕ) : (∑ i ∈ Finset.range n, poissonTail a (i+k+1)) =
      excess a k - excess a (n+k) := by
    simpa only [zero_add, Nat.add_right_comm _ 1 k, excess_diff] using
      Finset.sum_range_sub' (fun i => excess a (i+k)) n
  simp only [e]
  simpa only [sub_zero, Function.comp_apply] using
    tendsto_const_nhds (x := excess a k) |>.sub ((excess_tendsto_zero ha).comp
      (tendsto_add_atTop_nat k))

theorem poissonTail_summable {a : ℝ} (ha : 0 ≤ a) : Summable (poissonTail a) := by
  apply (summable_nat_add_iff 1).mp
  simpa only [add_zero] using (poissonTail_hasSum ha 0).summable

end FinitePoissonSplitting
