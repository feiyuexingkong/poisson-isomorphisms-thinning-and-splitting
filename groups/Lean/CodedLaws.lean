module

public import CodedLayers

@[expose] public section

/-!
# Cancellation in the unconditional output distribution
-/

open MeasureTheory Set Filter Function IIDCloud
open Real FinitePoissonSplitting
open scoped ENNReal

noncomputable section
namespace PoissonGroups
namespace Signal

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} {G : Set (S ≃ᵐ S)}
  {a b : ℝ} {m : ℕ} (R : Signal a b m) (W V : History ν G)

lemma bias_tune (hi : ∀ i : ℕ, a < i → ∀ x, (V i).v x = 0) (n i : ℕ)
    (U : Set (Cloud S)) :
    bias (R.tune W V n i) U = bias (V i) U + R.amp i (n-i) * bias (W i) U := by
  by_cases k : i < n
  · by_cases p : a < i
    · rw [tune,ite_eq_left ⟨k,p⟩,Correction.bias_scale]
      have : bias (V i) U = 0 := by simp [bias,hi i p]
      rw [this,zero_add]
    simp [tune,amp,p]
  simp [tune,k,Nat.sub_eq_zero_of_le (not_lt.mp k),R.zero]

variable [IsProbabilityMeasure ν] [MeasurableEq S]

lemma cancel_diag {U : Set (Cloud S)} (hu : MeasurableSet U) :
    HasSum (diag (fun i j => R.h.plan.t i j * R.amp i j * bias (W i) U)) 0 := by
  have M := R.h.plan.left R.h.cpos R.h.dpos
  have hq := (expTerm_summable a).mul_left (exp b)
  have hst : Summable (fun z : ℕ × ℕ => R.h.plan.t z.1 z.2) := by
    refine (summable_prod_of_nonneg (fun z => M.nonneg _ _)).mpr
      ⟨fun i => (M.row i).summable, hq.congr (fun i => (M.row i).tsum_eq.symm)⟩
  have ht : Summable (fun z : ℕ × ℕ => R.h.plan.t z.1 z.2 * R.amp z.1 z.2 * bias (W z.1) U) := by
    refine Summable.of_norm_bounded hst fun z => ?_
    rw [norm_mul,norm_mul,Real.norm_eq_abs,abs_of_nonneg (M.nonneg _ _),mul_assoc]
    exact mul_le_of_le_one_right (M.nonneg _ _)
      ((mul_le_of_le_one_right (norm_nonneg _) (bias_bound _ hu)).trans (R.bound _ _))
  have h := diag_sum (T := fun i j => R.h.plan.t i j * R.amp i j * bias (W i) U) ht
  rw [ht.tsum_prod] at h
  simpa only [tsum_mul_right,fun i => (R.cancel i).tsum_eq,zero_mul,tsum_zero] using h

theorem balance_sum {F : ∀ n, LabelRule S n} (hi : ∀ i : ℕ, a < i → ∀ x, (V i).v x = 0)
    (law : ∀ n, Balance (R.tune W V n) (expTerm (a+b))
      (fun i => exp b * expTerm a i) R.h.plan.t (F n))
    {U : Set (Cloud S)} (hu : MeasurableSet U) :
    HasSum (fun n => expTerm (a+b) n * ∫ x, hit U (F n x) ∂iid ν n)
      (∑' i, exp b * expTerm a i * base ν U i) := by
  let Q (i : ℕ) := exp b * expTerm a i
  have M := R.h.plan.left R.h.cpos R.h.dpos
  have hq : Summable Q := (expTerm_summable a).mul_left (exp b)
  have hb := weighted_summable M hq (w := base ν U) (base_bound hu)
  have hv := weighted_summable M hq (w := fun i => bias (V i) U)
    (fun i => bias_bound (V i) hu)
  let w (i : ℕ) := base ν U i - bias (V i) U
  have hw : ∀ i, ‖w i‖ ≤ 2 := fun i => (norm_sub_le _ _).trans
    ((add_le_add (base_bound hu i) (bias_bound (V i) hu)).trans (by norm_num))
  have h := hv.hasSum.add (M.weighted_sum hq hw)
  have eq : (∑' i, Q i * w i) =
      (∑' i, Q i * base ν U i) - ∑' i, Q i * bias (V i) U := by
    simp only [w,Q,mul_sub,hb.tsum_sub hv]
  rw [eq,show ∀ x y : ℝ, x + (y-x) = y from fun _ _ => by ring] at h
  have h' := h.sub (R.cancel_diag W hu)
  rw [sub_zero] at h'
  refine h'.congr_fun fun n => ?_
  rw [law n U hu,R.tune_self,add_sub_assoc]
  apply congrArg (exp b * expTerm a n * bias (V n) U + ·)
  rw [diag,diag,diag,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [R.bias_tune W V hi]
  unfold w
  ring

theorem map_process (F : Cloud S → Cloud S) (mf : Measurable F)
    (hi : ∀ i : ℕ, a < i → ∀ x, (V i).v x = 0)
    (law : ∀ n, Balance (R.tune W V n) (expTerm (a+b))
      (fun i => exp b * expTerm a i) R.h.plan.t (F ∘ sample (n := n))) :
    (process ν (a+b)).map F = process ν a := by
  have ha := R.h.cpos
  have hb := R.h.dpos
  have := process_probability ν ha.le
  have := process_probability ν (add_pos ha hb).le
  apply Measure.ext
  intro U hu
  rw [Measure.map_apply mf hu]
  suffices e : (process ν (a+b)).real (F ⁻¹' U) = (process ν a).real U by
    simpa only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] using
      congrArg ENNReal.ofReal e
  have hs := R.balance_sum W V (F := fun n => F ∘ sample (n := n)) hi law hu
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

end Signal
end PoissonGroups
