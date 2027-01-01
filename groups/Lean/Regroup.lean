module

public import LayerBalance
public import ProcessLaw
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Ring

@[expose] public section

/-!
# Summing the corrections

For each count the signed discrepancy is absorbed by the whole row of
proper cells. Absolute summability justifies the change from diagonals
to rows. Testing the resulting identity on every configuration event
gives equality of the two probability measures.
-/

open MeasureTheory Set Filter Function IIDCloud
open Real FinitePoissonSplitting
open scoped ENNReal

noncomputable section
namespace PoissonGroups

variable {S : Type*} [MeasurableSpace S] {n : ℕ} {ν : Measure S}
  {G : Set (S ≃ᵐ S)} {a b : ℝ} {P Q : ℕ → ℝ} {t : Table}

lemma diag_sum {T : Table} (hs : Summable (fun z : ℕ × ℕ => T z.1 z.2)) :
    HasSum (diag T) (∑' z : ℕ × ℕ, T z.1 z.2) := by
  let e : (Σ n : ℕ, ↥(Finset.antidiagonal n)) ≃ ℕ × ℕ :=
    Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd
  have hs' : Summable (fun z : Σ n : ℕ, ↥(Finset.antidiagonal n) =>
      T z.2.val.1 z.2.val.2) := e.summable_iff.mpr hs
  rw [← e.tsum_eq (fun z : ℕ × ℕ => T z.1 z.2)]
  change HasSum _ (∑' z : Σ n : ℕ, ↥(Finset.antidiagonal n), T z.2.val.1 z.2.val.2)
  rw [hs'.tsum_sigma]
  refine hs'.sigma.hasSum.congr_fun fun n => ?_
  rw [tsum_fintype,diag,← Finset.Nat.sum_antidiagonal_eq_sum_range_succ T,
    ← Finset.sum_finset_coe]
  rfl

lemma Margin.weighted_sum (M : Margin P Q t) (hq : Summable Q)
    {w : ℕ → ℝ} (hw : ∀ i, ‖w i‖ ≤ 2) :
    HasSum (diag (fun i j => t i j * w i)) (∑' i, Q i * w i) := by
  have hst : Summable (fun z : ℕ × ℕ => t z.1 z.2) := by
    refine (summable_prod_of_nonneg (fun z => M.nonneg _ _)).mpr
      ⟨fun i => (M.row i).summable, hq.congr (fun i => (M.row i).tsum_eq.symm)⟩
  have ht : Summable (fun z : ℕ × ℕ => t z.1 z.2 * w z.1) := by
    refine Summable.of_norm_bounded (hst.mul_right 2) fun z => ?_
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (M.nonneg _ _)]
    exact mul_le_mul_of_nonneg_left (hw _) (M.nonneg _ _)
  have h := diag_sum (T := fun i j => t i j * w i) ht
  rw [ht.tsum_prod] at h
  simpa only [tsum_mul_right,fun i => (M.row i).tsum_eq] using h

variable [IsProbabilityMeasure ν] [MeasurableEq S]

lemma bias_bound (V : Correction ν G n) {U : Set (Cloud S)} (hu : MeasurableSet U) :
    ‖bias V U‖ ≤ 1 := by
  have it := integral_bdd_mul (μ := iid ν n) V.meas V.bound (score_meas hu) (score_bound U)
  have bd (x : Tuple S n) : ‖V.v x * score U x‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_mul (V.bound _) (score_bound _ _) (norm_nonneg _) zero_le_one).trans (by simp)
  exact (norm_integral_le_integral_norm _).trans
    ((integral_mono it.norm (integrable_const 1) bd).trans (by simp))

lemma base_bound {U : Set (Cloud S)} (hu : MeasurableSet U) (n : ℕ) :
    ‖base ν U n‖ ≤ 1 := by
  have it := EquivariantThinning.Boxes.int_bdd (μ := iid ν n)
    (score_meas hu) (score_bound U)
  exact (norm_integral_le_integral_norm _).trans
    ((integral_mono it.norm (integrable_const 1) (score_bound U)).trans (by simp))

omit [IsProbabilityMeasure ν] [MeasurableEq S] in
lemma weighted_summable (M : Margin P Q t) (hq : Summable Q)
    {w : ℕ → ℝ} (hw : ∀ i, ‖w i‖ ≤ 1) :
    Summable (fun i => Q i * w i) := by
  refine Summable.of_norm_bounded hq fun i => ?_
  rw [norm_mul,Real.norm_eq_abs,abs_of_pos (M.output _)]
  exact mul_le_of_le_one_right (M.output _).le (hw _)

theorem balance_sum (M : Margin P Q t) (hq : Summable Q)
    (V : History ν G) {F : ∀ n, LabelRule S n} (law : ∀ n, Balance V P Q t (F n))
    {U : Set (Cloud S)} (hu : MeasurableSet U) :
    HasSum (fun n => P n * ∫ x, hit U (F n x) ∂iid ν n) (∑' i, Q i * base ν U i) := by
  have hb := weighted_summable M hq (w := base ν U) (base_bound hu)
  have hv := weighted_summable M hq (w := fun i => bias (V i) U)
    (fun i => bias_bound (V i) hu)
  let w (i : ℕ) := base ν U i - bias (V i) U
  have hw : ∀ i, ‖w i‖ ≤ 2 := fun i => (norm_sub_le _ _).trans
    ((add_le_add (base_bound hu i) (bias_bound (V i) hu)).trans (by norm_num))
  have h := hv.hasSum.add (M.weighted_sum hq hw)
  have eq : (∑' i, Q i * w i) =
      (∑' i, Q i * base ν U i) - ∑' i, Q i * bias (V i) U := by
    simp only [w,mul_sub,hb.tsum_sub hv]
  rw [eq,show ∀ x y : ℝ, x + (y-x) = y from fun _ _ => by ring] at h
  exact h.congr_fun (fun n => law n U hu)

/-- Transfer the entire family of count-stratum balances to the
unconditional Poisson law of one output. -/
theorem map_process (ha : 0 < a) (hb : 0 < b)
    (M : Margin (expTerm (a+b)) (fun i => exp b * expTerm a i) t)
    (V : History ν G) (F : Cloud S → Cloud S) (mf : Measurable F)
    (law : ∀ n, Balance V (expTerm (a+b)) (fun i => exp b * expTerm a i) t
      (F ∘ sample (n := n))) :
    (process ν (a+b)).map F = process ν a := by
  have := process_probability ν ha.le
  have := process_probability ν (add_pos ha hb).le
  apply Measure.ext
  intro U hu
  rw [Measure.map_apply mf hu]
  suffices e : (process ν (a+b)).real (F ⁻¹' U) = (process ν a).real U by
    simpa only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] using
      congrArg ENNReal.ofReal e
  have hs := balance_sum M ((expTerm_summable a).mul_left (exp b)) V
    (F := fun n => F ∘ sample (n := n)) law hu
  have hn := (hs.mul_left (exp (-(a+b))))
  have hl : HasSum (fun n => exp (-(a+b)) * (expTerm (a+b) n *
      ∫ x, hit U (F (sample (n := n) x)) ∂iid ν n))
      ((process ν (a+b)).real (F ⁻¹' U)) := by
    refine (process_sum ν (add_pos ha hb).le (mf hu)).congr_fun fun n => ?_
    rw [mul_assoc]
    congr 1
  have he : exp (-(a+b)) * (∑' i, exp b * expTerm a i * base ν U i) =
      (process ν a).real U := by
    rw [← tsum_mul_left,← (process_sum ν ha.le hu).tsum_eq]
    refine tsum_congr fun i => ?_
    change exp (-(a+b)) * (exp b * expTerm a i * base ν U i) =
      exp (-a) * expTerm a i * base ν U i
    rw [← mul_assoc,← mul_assoc,← Real.exp_add,show -(a+b)+b = -a by ring]
  exact (hl.unique hn).trans he

end PoissonGroups
