module

public import ThirdOrder

@[expose] public section

/-!
# Savings at the endpoint of the unrestricted interval
-/
open MeasureTheory Set Filter IIDCloud Real
noncomputable section
namespace EquivariantThinning
namespace TV
open Counts EquivariantThinning.Ordering

variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
variable {ν : Measure S} [IsProbabilityMeasure ν] [NullSingletonClass ν]
variable {G : Set (S ≃ᵐ S)} {a x y k : ℝ}

def below (ν : Measure S) (G : Set (S ≃ᵐ S)) (x : ℝ) :=
  massSet ν G ∩ Icc 0 x

def rho (ν : Measure S) (G : Set (S ≃ᵐ S)) (x : ℝ) := sSup (below ν G x)

def fraction (ν : Measure S) (G : Set (S ≃ᵐ S)) (x : ℝ) := rho ν G x / x

def endpoint (a : ℝ) := success (pois (U a))

def saving (ν : Measure S) (G : Set (S ≃ᵐ S)) (a : ℝ) :=
  tau ν G * pois a 2 - thirdValue ν G (pois a) (endpoint a)

def scaled (ν : Measure S) (G : Set (S ≃ᵐ S)) (a : ℝ) := saving ν G a / a^3

def gain (ν : Measure S) (G : Set (S ≃ᵐ S)) (a : ℝ) :=
  (tau ν G * pois a 2 - best ν G (pois a) (pois (U a))) / a^3

def radius (τ a : ℝ) := τ*a/2

omit [StandardBorelSpace S] [IsProbabilityMeasure ν] [NullSingletonClass ν] in
lemma below_nonempty (ν : Measure S) (G : Set (S ≃ᵐ S)) (h : 0 ≤ x) :
    (below ν G x).Nonempty := ⟨0,zero_massSet ν G,le_rfl,h⟩

omit [StandardBorelSpace S] [IsProbabilityMeasure ν] [NullSingletonClass ν] in
lemma below_le (ν : Measure S) (G : Set (S ≃ᵐ S)) (x : ℝ) :
    x ∈ upperBounds (below ν G x) := fun _ h => h.2.2

omit [StandardBorelSpace S] [IsProbabilityMeasure ν] [NullSingletonClass ν] in
lemma le_rho (h : k ∈ below ν G x) : k ≤ rho ν G x :=
  le_csSup ⟨_,below_le ν G x⟩ h

omit [StandardBorelSpace S] [IsProbabilityMeasure ν] [NullSingletonClass ν] in
lemma rho_bounds (ν : Measure S) (G : Set (S ≃ᵐ S)) (h : 0 ≤ x) :
    0 ≤ rho ν G x ∧ rho ν G x ≤ x :=
  ⟨le_rho ⟨zero_massSet ν G,le_rfl,h⟩,
    csSup_le (below_nonempty ν G h) (below_le ν G x)⟩

omit [StandardBorelSpace S] [IsProbabilityMeasure ν] [NullSingletonClass ν] in
lemma fraction_unit (ν : Measure S) (G : Set (S ≃ᵐ S)) (h : 0 < x) :
    0 ≤ fraction ν G x ∧ fraction ν G x ≤ 1 :=
  ⟨div_nonneg (rho_bounds ν G h.le).1 h.le,(div_le_one h).mpr (rho_bounds ν G h.le).2⟩

lemma endpoint_eq (ha : 0 ≤ a) : endpoint a = tail (pois a) 2 := by
  rw [endpoint,success,pois_zero,empty_sum ha,tail_two]
  ring

lemma endpoint_pos (ha : 0 < a) : 0 < endpoint a := by
  have e := tail_nonneg (pois_law ha.le) 3
  rw [tail,before_succ] at e
  rw [endpoint_eq ha.le,tail]
  linarith only [e,pair_pos ha]

lemma endpoint_strict (ha : 0 < a) (ha' : a ≤ 1) : endpoint a < pois a 1 := by
  simpa [endpoint] using success_strict ha ha' (t := 1) le_rfl

lemma endpoint_delta (ha : 0 ≤ a) (τ : ℝ) :
    shortfall (pois a) (endpoint a) τ = τ * pois a 2 := by
  rw [shortfall,endpoint_eq ha,tail_two]
  ring

lemma radius_identity (τ a : ℝ) : radius τ a * pois a 1 = τ * pois a 2 :=
  pair_ratio a τ

omit [StandardBorelSpace S] [NullSingletonClass ν] in
theorem saving_lower (ν : Measure S) [IsProbabilityMeasure ν] (G : Set (S ≃ᵐ S))
    (ha : 0 < a) (ha' : a ≤ 1) :
    endpoint a * rho ν G (radius (tau ν G) a) ≤ saving ν G a := by
  have l := endpoint_pos ha
  have r : 0 ≤ radius (tau ν G) a := div_nonneg (mul_nonneg (tau_unit ν G).1 ha.le) (by norm_num)
  rw [mul_comm,← le_div_iff₀ l]
  refine csSup_le (below_nonempty ν G r) ?_
  rintro k ⟨h,_,e⟩
  rw [le_div_iff₀ l]
  have c := third_le ν G (endpoint_strict ha ha').le h
  have v := mul_le_mul_of_nonneg_right e ((pois_law ha.le).nonneg 1)
  rw [radius_identity] at v
  rw [candidate,endpoint_delta ha.le,max_eq_left (by linarith only [v])] at c
  unfold saving
  linarith only [c]

omit [StandardBorelSpace S] [NullSingletonClass ν] in
theorem saving_upper (ν : Measure S) [IsProbabilityMeasure ν] (G : Set (S ≃ᵐ S))
    (ha : 0 < a) (ha' : a ≤ 1) (hy : 0 ≤ y)
    (bound : tau ν G * pois a 2 ≤ y * (pois a 1 - endpoint a)) :
    saving ν G a ≤ endpoint a * rho ν G y := by
  rw [saving,sub_le_comm]
  refine le_csInf ⟨_,0,zero_massSet ν G,rfl⟩ ?_
  rintro _ ⟨k,h,rfl⟩
  have l := endpoint_pos ha
  rw [candidate,endpoint_delta ha.le]
  rcases le_or_gt k y with e|e
  · have n : 0 ≤ k := by obtain ⟨A,_,rfl⟩ := h; exact measureReal_nonneg
    have a1 := mul_le_mul_of_nonneg_left (le_rho ⟨h,n,e⟩) l.le
    have a2 := le_max_left (tau ν G * pois a 2 - pois a 1 * k) 0
    linarith only [a1,a2]
  · have a1 := mul_nonneg l.le (rho_bounds ν G hy).1
    have a2 := le_max_right (tau ν G * pois a 2 - pois a 1 * k) 0
    have a3 := mul_le_mul_of_nonneg_right e.le (sub_nonneg.mpr (endpoint_strict ha ha').le)
    linarith only [a1,a2,a3,bound]

theorem gain_close (hG : ∀ g ∈ G, MeasurePreserving g ν ν) (stat : PairStatistic ν G)
    (ha : 0 < a) (ha' : a ≤ 1/2) :
    |gain ν G a - scaled ν G a| ≤ a := by
  have h := third_uniform hG stat ha ha' (t := 1) zero_le_one le_rfl
  rw [one_mul] at h
  rw [gain,scaled,saving,← sub_div,sub_sub_sub_cancel_left,abs_div,abs_sub_comm,
    abs_of_pos (show 0 < a^3 by positivity),div_le_iff₀ (by positivity)]
  rw [show a*a^3 = a^4 by ring]
  exact h

end TV
end EquivariantThinning
