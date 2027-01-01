module

public import RampSlope

@[expose] public section

/-! # Mass bounds controlling the normalizing constant of the ramp -/
open MeasureTheory Set Filter Function Real PoissonGroups
open scoped Topology
noncomputable section
namespace FinitePoissonSplitting
namespace Completion


variable {a ε : ℝ} {k : ℕ}

def weight (a : ℝ) (f : ℕ → ℝ) (i : ℕ) := mass a i * f i

lemma weight_sum (ha : 0 < a) {f : ℕ → ℝ} (l : ∀ i, 0 ≤ f i) (u : ∀ i, f i ≤ 1) :
    Summable (weight a f) :=
  Summable.of_nonneg_of_le (fun i => mul_nonneg (mass_nonneg ha.le i) (l i))
    (fun i => mul_le_of_le_one_right (mass_nonneg ha.le i) (u i)) (mass_summable a)

lemma base_upper (ha : 0 < a) (he : 0 < ε) (hk : (k:ℝ)+1+10/ε ≤ a) :
    (∑' i, weight a (negative a ε) i) ≤ poissonTail a k := by
  have hs := weight_sum ha (negative_ge a ε) (negative_le a ε)
  have e : (∑ i ∈ Finset.range k,weight a (negative a ε) i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have h : (i:ℝ) < k := by exact_mod_cast Finset.mem_range.mp hi
    simp [weight,negative,level_full he (i := i) (show (i:ℝ)+1+10/ε ≤ a by linarith)]
  rw [← hs.sum_add_tsum_nat_add k,e,zero_add]
  exact ((summable_nat_add_iff k).mpr hs).tsum_le_tsum
    (fun i => mul_le_of_le_one_right (mass_nonneg ha.le (i+k)) (negative_le a ε _))
    (mass_tail_summable a k)

lemma shifted_first (ha : 0 < a) (k : ℕ) :
    (∑ i ∈ Finset.range (k+1), mass a i * ((i:ℝ)/a)) = 1-poissonTail a k := by
  rw [Finset.sum_range_succ',poissonTail_finite]
  simp only [Nat.cast_zero,zero_div,mul_zero,add_zero,sub_sub_cancel]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.cast_add_one,← mul_div_assoc,div_eq_iff ha.ne',mul_comm,mass_succ,mul_comm]

lemma base_lower (ha : 0 < a) (he : 0 < ε) (hk : (k:ℝ)+1+10/ε ≤ a) :
    1-poissonTail a k - 4/a ≤ ∑' i, weight a (positive a ε) i := by
  have hs := weight_sum ha (positive_ge a ε) (positive_le ha he)
  have e : (∑ i ∈ Finset.range (k+1), mass a i * ((i:ℝ)/a-4/a)) ≤
      ∑ i ∈ Finset.range (k+1),weight a (positive a ε) i := by
    apply Finset.sum_le_sum
    intro i hi
    have h : (i:ℝ) ≤ k := by
      exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    rw [weight,positive,level_full he (i := i) (show (i:ℝ)+1+10/ε ≤ a by linarith),
      mul_one,← sub_div]
    exact mul_le_mul_of_nonneg_left (le_max_right ..) (mass_nonneg ha.le _)
  simp only [mul_sub,Finset.sum_sub_distrib,shifted_first ha,← Finset.sum_mul] at e
  have m : ∑ i ∈ Finset.range (k+1), mass a i ≤ 1 := by
    linarith [poissonTail_finite a (k+1),poissonTail_nonneg ha.le (k+1)]
  have z := mul_le_of_le_one_left (by positivity : 0 ≤ 4/a) m
  exact (sub_le_sub_left z _).trans (e.trans (hs.sum_le_tsum _
    (fun i _ => mul_nonneg (mass_nonneg ha.le i) (positive_ge a ε i))))

lemma close_profile (he : 0 < ε) (hu : ε ≤ 1/100)
    (ha : (1+10/ε)*(1+2/ε) ≤ a) (h : 4/a ≤ ε/10)
    (hk : (k:ℝ)+1+10/ε ≤ a) (hm : poissonTail a k ≤ 1/2+ε/10) :
    ∃ s, Profile a ε s := by
  have pa : 0 < a := (show 0 < (1+10/ε)*(1+2/ε) by positivity).trans_le ha
  let p := ∑' i, weight a (positive a ε) i
  let n := ∑' i, weight a (negative a ε) i
  have l : 1/2-ε/5 ≤ p := by
    have w := base_lower pa he hk
    unfold p; linarith
  have r : n ≤ 1/2+ε/10 := (base_upper pa he hk).trans hm
  have x : 0 < p := by linarith
  have y : 0 ≤ n := tsum_nonneg fun i => mul_nonneg (mass_nonneg pa.le i) (negative_ge _ _ _)
  have w : n/p ≤ 1+ε := (div_le_iff₀ x).mpr (by
    linarith [mul_le_mul_of_nonneg_left l he.le,mul_le_mul_of_nonneg_left hu he.le])
  let u := n/p
  refine ⟨ramp a ε u,ramp_profile he hu ha (div_nonneg y x.le) w ?_⟩
  have ps : HasSum (weight a (positive a ε)) p :=
    (weight_sum pa (positive_ge a ε) (positive_le pa he)).hasSum
  have ns : HasSum (weight a (negative a ε)) n :=
    (weight_sum pa (negative_ge a ε) (negative_le a ε)).hasSum
  have eq := (ps.mul_left u).sub ns
  rw [show u*p=n by exact div_mul_cancel₀ _ x.ne',sub_self] at eq
  exact eq.congr_fun fun i => by unfold weight ramp; ring

end Completion
end FinitePoissonSplitting
