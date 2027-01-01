module

public import ExpTerms
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# A uniform right-tail estimate

A first moment estimate gives the geometric-tail bound without a series
comparison at a moving ratio. In particular the two costs of the
six-entry move above the mode are covered by the original product law.
-/

open Real
noncomputable section
namespace FinitePoissonSplitting

def expTail (c : ℝ) (k : ℕ) := ∑' d : ℕ, expTerm c (d+k)

lemma expTail_step (c : ℝ) (k : ℕ) :
    expTail c k = expTerm c k + expTail c (k+1) := by
  have h := (summable_nat_add_iff k).mpr (expTerm_summable c)
  simpa only [expTail, Nat.zero_add, Nat.add_right_comm _ 1 k, Nat.add_assoc]
    using h.tsum_eq_zero_add

lemma expTail_nonneg {c : ℝ} (hc : 0 ≤ c) (k : ℕ) : 0 ≤ expTail c k :=
  tsum_nonneg fun _ => expTerm_nonneg hc _

lemma expTerm_after_mode {c : ℝ} (hc : 0 ≤ c) {k : ℕ} (hk : c ≤ k) (d : ℕ) :
    expTerm c (d+k) ≤ expTerm c k := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.add_right_comm _ 1 k]
    refine le_trans ?_ ih
    refine (mul_le_mul_iff_right₀ (by positivity : 0 < ((d+k : ℕ) : ℝ)+1)).mp ?_
    rw [expTerm_succ]
    apply mul_le_mul_of_nonneg_right _ (expTerm_nonneg hc _)
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) d]

lemma expTail_first_moment {c : ℝ} (hc : 0 ≤ c) {k : ℕ} (hk : c ≤ k) :
    (∑' d : ℕ, (d:ℝ) * expTerm c (d+k)) ≤ c * expTerm c k ∧
      Summable (fun d : ℕ => (d:ℝ) * expTerm c (d+k)) := by
  let f (d : ℕ) := (d:ℝ) * expTerm c (d+k)
  have h : Summable (fun d : ℕ => expTerm c (d+k)) :=
    (summable_nat_add_iff k).mpr (expTerm_summable c)
  have hs : Summable (fun d : ℕ => expTerm c (d+(k+1))) :=
    (summable_nat_add_iff (k+1)).mpr (expTerm_summable c)
  have he (d : ℕ) : f (d+1) ≤ c * (expTerm c (d+k) - expTerm c (d+(k+1))) := by
    unfold f
    rw [Nat.add_right_comm _ 1 k,← Nat.add_assoc, Nat.cast_add, Nat.cast_one, mul_sub]
    rw [← expTerm_succ c (d+k)]
    push_cast
    nlinarith [mul_nonneg (sub_nonneg.mpr hk) (expTerm_nonneg hc (d+k+1))]
  have sg := (h.sub hs).mul_left c
  have sf : Summable (fun d => f (d+1)) :=
    Summable.of_nonneg_of_le (fun d => mul_nonneg (Nat.cast_nonneg _) (expTerm_nonneg hc _)) he sg
  have sf' : Summable f := (summable_nat_add_iff 1).mp sf
  refine ⟨?_,sf'⟩
  change (∑' d, f d) ≤ _
  rw [sf'.tsum_eq_zero_add,show f 0 = 0 by simp [f],zero_add]
  refine le_trans (sf.tsum_le_tsum he sg) ?_
  rw [tsum_mul_left,h.tsum_sub hs]
  change c * (expTail c k - expTail c (k+1)) ≤ _
  rw [expTail_step c k,add_sub_cancel_right]

lemma expTail_split {c : ℝ} (hc : 0 ≤ c) {k : ℕ} (hk : c ≤ k)
    {s : ℕ} (hs : 0 < (s:ℝ)) :
    expTail c k ≤ (s + c/s) * expTerm c k := by
  obtain ⟨hbound,hsm⟩ := expTail_first_moment hc hk
  let g (d : ℕ) := if d < s then expTerm c k else 0
  have hg : HasSum g ((s:ℝ) * expTerm c k) := by
    have hall : HasSum g (∑ d ∈ Finset.range s, g d) :=
      hasSum_sum_of_ne_finset_zero (fun d hd => ite_eq_right (mt Finset.mem_range.mpr hd))
    have he : ∑ d ∈ Finset.range s, g d = ∑ _ ∈ Finset.range s, expTerm c k :=
      Finset.sum_congr rfl (fun _ hd => ite_eq_left (Finset.mem_range.mp hd))
    simpa only [he,Finset.sum_const,Finset.card_range,nsmul_eq_mul] using hall
  have h (d : ℕ) : expTerm c (d+k) ≤ g d + (d * expTerm c (d+k))/s := by
    unfold g
    split
    · exact le_add_of_le_of_nonneg (expTerm_after_mode hc hk d)
        (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (expTerm_nonneg hc _)) hs.le)
    · next hd =>
      rw [zero_add, le_div_iff₀ hs, mul_comm]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (not_lt.mp hd)) (expTerm_nonneg hc _)
  refine le_trans (((summable_nat_add_iff k).mpr (expTerm_summable c)).tsum_le_tsum
    h (hg.summable.add (hsm.div_const _))) ?_
  rw [hg.summable.tsum_add (hsm.div_const _),hg.tsum_eq,tsum_div_const,
    add_mul, div_mul_eq_mul_div]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right hbound hs.le)

/-- Bound used to move the two tails of the independent table. -/
theorem expTail_bound {c : ℝ} (hc : 0 < c) {k : ℕ} (hk : c ≤ k) :
    expTail c k ≤ (2 * √c + 1) * expTerm c k := by
  let s := ⌈√c⌉₊
  have hr := Real.sqrt_pos.mpr hc
  have hs : √c ≤ (s:ℝ) := Nat.le_ceil _
  have hs' : (s:ℝ) < √c + 1 := Nat.ceil_lt_add_one hr.le
  have hd : c / s ≤ √c := (div_le_iff₀ (hr.trans_le hs)).mpr
    (by nlinarith [Real.sq_sqrt hc.le])
  exact (expTail_split hc.le hk (hr.trans_le hs)).trans
    (mul_le_mul_of_nonneg_right (by linarith) (expTerm_pos hc k).le)

end FinitePoissonSplitting
