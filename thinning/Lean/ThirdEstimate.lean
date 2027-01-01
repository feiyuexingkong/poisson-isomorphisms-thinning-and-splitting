module

public import Profile

@[expose] public section

/-!
# Comparing to the singleton target in the third-order estimate
-/
open Real MeasureTheory Set IIDCloud
noncomputable section
namespace EquivariantThinning
namespace TV
open Counts Pair

def success (q : Counts.Seq) := 1 - q 0

def shortfall (p : Counts.Seq) (s τ : ℝ) := p 0 + p 1 + τ * p 2 - (1-s)

def remainder (p : Counts.Seq) (s τ : ℝ) :=
  tail p 2 * (max (shortfall p s τ) 0 / (p 1 - s)) ^ 2

variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
variable {p q : Counts.Seq} {a t τ : ℝ}

lemma success_unit (hq : Law q) : 0 ≤ success q ∧ success q ≤ 1 :=
  ⟨sub_nonneg.mpr (Law_le_one hq 0),sub_le_self _ (hq.nonneg 0)⟩

lemma tail_two (q : Counts.Seq) : tail q 2 = 1 - q 0 - q 1 := by
  simp only [tail,before_succ,before_zero,zero_add]
  ring

lemma success_dist (ν : Measure S) [IsProbabilityMeasure ν] (hq : Law q) :
    dist (process ν (binary (success q))) (process ν q) ≤ tail q 2 := by
  have u := success_unit hq
  have a := process_probability ν (binary_law u.1 u.2)
  have b := process_probability ν hq
  refine dist_le_one_side fun B m => ?_
  have h := process_lower ν hq m 2
  simp only [before_succ,before_zero,zero_add] at h
  have k := mul_le_of_le_one_right (tail_nonneg hq 2)
    (show pointProb ν 1 B ≤ 1 from measureReal_le_one)
  rw [binary_prob ν u.1 u.2 m,success]
  rw [tail_two] at k ⊢
  linarith only [h,k]

lemma success_compare (ν : Measure S) [IsProbabilityMeasure ν] (G : Set (S ≃ᵐ S))
    (hp : Law p) (hq : Law q) :
    best ν G p (binary (success q)) - tail q 2 ≤ best ν G p q ∧
    best ν G p q ≤ best ν G p (binary (success q)) + tail q 2 := by
  have u := success_unit hq
  have hr := binary_law u.1 u.2
  have a := process_probability ν hr
  have b := process_probability ν hq
  have h := success_dist ν hq
  refine ⟨?_,(best_triangle ν G hp hr hq).trans (add_le_add le_rfl h)⟩
  rw [dist_symm] at h
  exact sub_le_iff_le_add.mpr ((best_triangle ν G hp hq hr).trans (add_le_add le_rfl h))

lemma success_cap (ha : 0 ≤ a) (hi : t ≤ 1) :
    success (pois (t * U a)) ≤ tail (pois a) 2 := by
  have e := Real.exp_le_exp.mpr (neg_le_neg (mul_le_of_le_one_left (U_nonneg ha) hi))
  rw [empty_sum ha] at e
  rw [tail_two,success,pois_zero]
  linarith only [e]

lemma success_strict (ha : 0 < a) (ha' : a ≤ 1) (hi : t ≤ 1) :
    success (pois (t * U a)) < pois a 1 := by
  have l := Real.lt_log_one_add_of_pos (show 0 < 2*a by positivity)
  have z : a ≤ 2*(2*a)/(2*a+2) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have e : exp a < 1+2*a :=
    (Real.lt_log_iff_exp_lt (by positivity : 0 < 1+2*a)).mp (z.trans_lt l)
  have h := mul_lt_mul_of_pos_left e (exp_pos (-a))
  rw [← exp_add,neg_add_cancel,exp_zero] at h
  refine (success_cap ha.le hi).trans_lt ?_
  rw [tail_two,pois_zero,pois_one]
  linarith only [h]

lemma success_half (ha : 0 < a) (ha' : a ≤ 1 / 2) (hi : t ≤ 1) :
    success (pois (t * U a)) ≤ pois a 1 / 2 := by
  have l := Real.le_log_one_add_of_nonneg (show 0 ≤ 3*a/2 by positivity)
  have z : a ≤ 2*(3*a/2)/(3*a/2+2) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have e : exp a ≤ 1+3*a/2 :=
    (Real.le_log_iff_exp_le (by positivity : 0 < 1+3*a/2)).mp (z.trans l)
  have h := mul_le_mul_of_nonneg_left e (exp_pos (-a)).le
  rw [← exp_add,neg_add_cancel,exp_zero] at h
  refine (success_cap ha.le hi).trans ?_
  rw [tail_two,pois_zero,pois_one]
  linarith only [h]

lemma tail_two_upper (ha : 0 ≤ a) : tail (pois a) 2 ≤ a^2 / 2 := by
  rw [tail_two,sub_sub,← empty_sum ha]
  linarith only [Real.add_one_le_exp (-U a),U_upper ha]

lemma target_tail (ha : 0 ≤ a) (lo : 0 ≤ t) (hi : t ≤ 1) :
    tail (pois (t * U a)) 2 ≤ a^4 / 4 := by
  have u := U_nonneg ha
  have n := mul_nonneg lo u
  have l := (mul_le_of_le_one_left u hi).trans (U_upper ha)
  have h := pow_le_pow_left₀ n l 2
  refine le_trans ?_ (show (a^2/2)^2 ≤ a^4/4 by exact le_of_eq (by ring))
  exact (tail_two_upper n).trans ((half_le_self (sq_nonneg _)).trans h)

lemma remainder_upper (ha : 0 < a) (ha' : a ≤ 1 / 2) (hi : t ≤ 1) (hτ : τ ≤ 1) :
    remainder (pois a) (success (pois (t * U a))) τ ≤ a^4 / 2 := by
  let p := pois a
  let s := success (pois (t * U a))
  have p2 := (pois_law ha.le).nonneg 2
  have d : max (shortfall p s τ) 0 ≤ p 2 := by
    have c : s ≤ tail p 2 := success_cap ha.le hi
    rw [tail_two] at c
    refine max_le ?_ p2
    unfold shortfall
    linarith only [c,mul_le_of_le_one_left (show 0 ≤ p 2 from p2) hτ]
  have sub : 0 < p 1 - s := sub_pos.mpr (success_strict ha (by linarith) hi)
  have k : max (shortfall p s τ) 0 / (p 1 - s) ≤ a := by
    rw [div_le_iff₀ sub]
    refine d.trans ?_
    have h := mul_le_mul_of_nonneg_left (show s ≤ p 1 / 2 from success_half ha ha' hi) ha.le
    have e : a * p 1 / 2 = p 2 := by unfold p; rw [pois_one,pois_two]; ring
    linarith only [h,e]
  have l := pow_le_pow_left₀ (div_nonneg (le_max_right _ _) sub.le) k 2
  unfold remainder
  refine (mul_le_mul (tail_two_upper ha.le) l (sq_nonneg _) (by positivity)).trans ?_
  exact le_of_eq (by ring)

end TV
end EquivariantThinning
