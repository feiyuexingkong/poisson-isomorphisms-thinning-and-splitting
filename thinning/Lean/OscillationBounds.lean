module

public import OscillationBase

@[expose] public section

/-!
# Two changes of scale for the endpoint gain

The lower and upper estimates sample the set of attainable masses at
different radii. Both radii have explicit continuous right inverses.
-/
open MeasureTheory Set Filter IIDCloud Real
noncomputable section
namespace EquivariantThinning
namespace TV
open Counts EquivariantThinning.Ordering

variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
variable {ν : Measure S} [IsProbabilityMeasure ν] [NullSingletonClass ν]
variable {G : Set (S ≃ᵐ S)} {a x : ℝ}

def inflated (τ a : ℝ) := radius τ a / (1-a)

lemma endpoint_lower (ha : 0 ≤ a) : (1-a) * (a^2/2) ≤ endpoint a := by
  have h := tail_nonneg (pois_law ha) 3
  rw [tail,before_succ,pois_two] at h
  rw [endpoint_eq ha,tail]
  linarith only [h,mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-a)) (sq_nonneg a)]

lemma endpoint_small (ha : 0 ≤ a) (ha' : a ≤ 1/2) :
    endpoint a ≤ a * pois a 1 := by
  rw [endpoint_eq ha,pois_one]
  refine (tail_two_upper ha).trans ?_
  have h : 1/2 ≤ exp (-a) := by linarith [Real.add_one_le_exp (-a)]
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg a)]

lemma inflated_condition (ha : 0 < a) (ha' : a ≤ 1/2) {τ : ℝ} (ht : 0 ≤ τ) :
    τ * pois a 2 ≤ inflated τ a * (pois a 1 - endpoint a) := by
  have one : 0 < 1-a := by linarith
  have l : 0 ≤ radius τ a := div_nonneg (mul_nonneg ht ha.le) (by norm_num)
  rw [← radius_identity,inflated,div_mul_eq_mul_div,le_div_iff₀ one]
  linarith only [mul_le_mul_of_nonneg_left (endpoint_small ha.le ha') l]

omit [StandardBorelSpace S] [NullSingletonClass ν] [IsProbabilityMeasure ν] in
lemma rho_identity (ν : Measure S) (G : Set (S ≃ᵐ S)) (hx : 0 < x) :
    rho ν G x = fraction ν G x * x := (div_mul_cancel₀ _ hx.ne').symm

omit [StandardBorelSpace S] [NullSingletonClass ν] in
lemma amplitude_unit (ν : Measure S) [IsProbabilityMeasure ν] (G : Set (S ≃ᵐ S))
    (hx : 0 < x) :
    0 ≤ tau ν G / 4 * fraction ν G x ∧ tau ν G / 4 * fraction ν G x ≤ 1/4 := by
  obtain ⟨h,l⟩ := fraction_unit ν G hx
  have z : 0 ≤ tau ν G / 4 := div_nonneg (tau_unit ν G).1 (by norm_num)
  exact ⟨mul_nonneg z h,(mul_le_of_le_one_right z l).trans
    (div_le_div_of_nonneg_right (tau_unit ν G).2 (by norm_num))⟩

omit [StandardBorelSpace S] [NullSingletonClass ν] in
lemma scaled_lower (ht : 0 < tau ν G) (ha : 0 < a) (ha' : a ≤ 1/2) :
    tau ν G / 4 * fraction ν G (radius (tau ν G) a) - a ≤ scaled ν G a := by
  let x := radius (tau ν G) a
  have hx : 0 < x := div_pos (mul_pos ht ha) (by norm_num)
  have b := (mul_le_mul_of_nonneg_right (endpoint_lower ha.le) (rho_bounds ν G hx.le).1).trans
    (saving_lower ν G ha (by linarith))
  have l := (amplitude_unit ν G hx).2
  have step : tau ν G / 4 * fraction ν G x - a ≤ (1-a) * (tau ν G / 4 * fraction ν G x) := by
    linarith only [mul_le_mul_of_nonneg_left l ha.le,ha]
  refine step.trans ?_
  rw [scaled,le_div_iff₀ (by positivity)]
  rw [rho_identity ν G hx] at b
  convert b using 1
  unfold x radius
  ring

omit [StandardBorelSpace S] [NullSingletonClass ν] in
lemma scaled_upper (ht : 0 < tau ν G) (ha : 0 < a) (ha' : a ≤ 1/2) :
    scaled ν G a ≤ tau ν G / 4 * fraction ν G (inflated (tau ν G) a) + a := by
  have one : 0 < 1-a := by linarith
  let y := inflated (tau ν G) a
  have hy : 0 < y := div_pos (div_pos (mul_pos ht ha) (by norm_num)) one
  have b := saving_upper ν G ha (by linarith) hy.le (inflated_condition ha ha' ht.le)
  have e : endpoint a ≤ a^2/2 := by rw [endpoint_eq ha.le]; exact tail_two_upper ha.le
  have l := b.trans (mul_le_mul_of_nonneg_right e (rho_bounds ν G hy.le).1)
  have step : (tau ν G / 4 * fraction ν G y) / (1-a) ≤ tau ν G / 4 * fraction ν G y + a := by
    rw [div_le_iff₀ one]
    linarith only [mul_le_mul_of_nonneg_left (amplitude_unit ν G hy).2 ha.le,
      mul_le_mul_of_nonneg_left ha' ha.le,ha]
  refine le_trans ?_ step
  rw [scaled,div_le_iff₀ (by positivity)]
  rw [rho_identity ν G hy] at l
  convert l using 1
  unfold y inflated radius
  ring

/-- Explicit uniform squeeze for every action satisfying the pair-statistic condition. -/
theorem gain_bracket (hG : ∀ g ∈ G, MeasurePreserving g ν ν) (stat : PairStatistic ν G)
    (ht : 0 < tau ν G) (ha : 0 < a) (ha' : a ≤ 1/2) :
    tau ν G / 4 * fraction ν G (radius (tau ν G) a) - 2*a ≤ gain ν G a ∧
    gain ν G a ≤ tau ν G / 4 * fraction ν G (inflated (tau ν G) a) + 2*a := by
  obtain ⟨l,u⟩ := abs_le.mp (gain_close hG stat ha ha')
  exact ⟨by linarith only [l,scaled_lower ht ha ha'],
    by linarith only [u,scaled_upper ht ha ha']⟩

end TV
end EquivariantThinning
