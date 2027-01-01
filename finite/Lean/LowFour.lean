module

public import LowShift

@[expose] public section

/-! # The fourth layer includes the remaining mixed-pair correction -/
open MeasureTheory Set Filter Function IIDCloud PoissonGroups
noncomputable section
namespace FinitePoissonSplitting
namespace Minimum
open Trial Arms

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} {a b t : ℝ}
  {U : Set (Cloud S)} {M : Region ν (x a b)}

namespace Contact

def headPair : Port 2 4 := (initial 4).port 2
variable (C : Contact M (rho a b))

def singleFour (t : ℝ) (z : Tuple S 4) :=
  -(c4 a b t + tilt a b)*M.delta 0 z -
    (C.levy headPair z - tilt a b * M.delta 1 z)

def deltaFour (t : ℝ) (k : Slot 4) (z : Tuple S 4) :=
  if k = 1 then C.singleFour t z else if k = 2 then C.levy headPair z
    else if k = 3 then c4 a b t*M.delta 3 z else 0

lemma singleFour_meas (t : ℝ) : Measurable (C.singleFour t) :=
  (measurable_const.mul (M.delta_meas 0)).sub
    ((C.levy_meas headPair).sub (measurable_const.mul (M.delta_meas 1)))

lemma singleFour_pos (s : Band a b t) (T : Plan a b L) (z : Tuple S 4) :
    0 ≤ r3 a b T.z + C.singleFour t z := by
  have h : M.delta 0 z ≤ y a b := (M.delta_range _ _).2
  have v : M.delta 0 z - M.delta 1 z ≤ 1 :=
    by linarith [M.delta_range 0 z,M.delta_range 1 z]
  rw [singleFour]
  linarith [mul_le_mul_of_nonneg_left h s.c4_min,
    mul_le_mul_of_nonneg_left v s.tilt_lo,s.c4_y,s.tilt_hi,s.r3_low T,
    (C.levy_bounds s headPair z).2]

lemma four_total (t : ℝ) (z : Tuple S 4) :
    ∑ π : Perm 4, ∑ k, C.deltaFour t k (perm π z) = 0 := by
  have h : (fun w : Perm 4 => ∑ k : Fin 5, C.deltaFour t k (perm w z)) =
      (fun w => C.singleFour t (perm w z) + C.levy headPair (perm w z) +
        c4 a b t*M.delta 3 (perm w z)) := by
    funext w
    norm_num [Fin.sum_univ_succ,deltaFour]
    ring
  change (∑ π : Perm 4, ∑ k : Fin 5, C.deltaFour t k (perm π z)) = _
  rw [h]
  simp only [singleFour,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    M.delta_perm 0 3,M.delta_perm 1 3]
  ring

def four (s : Band a b t) (T : Plan a b L) : Shift S T 4 where
  adj := C.deltaFour t
  meas k := by
    by_cases h : k = 1
    · subst k
      exact C.singleFour_meas _
    by_cases e : k = 2
    · subst k
      exact C.levy_meas _
    by_cases p : k = 3
    · subst k
      exact measurable_const.mul (M.delta_meas 3)
    rw [show C.deltaFour t k = (fun _ => 0) by funext z; simp [deltaFour,h,e,p]]
    exact measurable_const
  balance := C.four_total t
  pos k z := by
    by_cases h : k = 1
    · subst k
      rw [small_slice T (by decide)]
      exact C.singleFour_pos s T z
    by_cases e : k = 2
    · subst k
      rw [small_slice T (by decide)]
      change 0 ≤ gap a b + C.levy headPair z
      linarith [(C.levy_bounds s headPair z).1]
    by_cases p : k = 3
    · subst k
      rw [small_slice T (by decide)]
      change 0 ≤ q3 a b T.z + c4 a b t*M.delta 3 z
      linarith [mul_le_mul_of_nonneg_left (M.delta_range 3 z).1 s.c4_min,
        s.c4_x,s.q3_low T]
    simp only [deltaFour,ite_eq_right h,ite_eq_right e,ite_eq_right p,add_zero]
    exact (s.mass T 4).nonneg _

variable [MeasurableEq S] [IsProbabilityMeasure ν]

lemma singleFour_left (s : Band a b t) (hu : MeasurableSet U) :
    Moment (iid ν 4) (fun z => score U (z ∘ (initial 4).port 1)) (C.singleFour t)
      (-(c4 a b t + 2*tilt a b)*M.bias U) := by
  let d : Port 1 4 := (initial 4).port 1
  have h := (M.delta_seen d hu).scale (-(c4 a b t+tilt a b))
  have q := C.levy_right_hidden s headPair d hu rfl (by decide)
  have v := (M.delta_fresh d hu (i := 1) (by decide)).scale (tilt a b)
  exact (h.minus (q.minus v)).changeValue (by ring)

lemma singleFour_right (s : Band a b t) (hu : MeasurableSet U) :
    Moment (iid ν 4) (fun z => score U (z ∘ (terminal 4).port 1)) (C.singleFour t) 0 := by
  let d : Port 3 4 := (terminal 4).port 1
  have h := (M.delta_fresh d hu (i := 0) (by decide)).scale (-(c4 a b t+tilt a b))
  have q := C.levy_left_hidden s headPair d hu (by decide)
  exact (h.minus q).changeValue (by ring)

def fourL (t : ℝ) (U : Set (Cloud S)) (k : Slot 4) :=
  if k = 1 then -(c4 a b t + 2*tilt a b)*M.bias U
  else if k = 2 then charge a b*C.bias (frac a b) U else 0

lemma four_law_left (s : Band a b t) (T : Plan a b L) (hu : MeasurableSet U) (k : Slot 4) :
    Moment (iid ν 4) (fun z => score U (z ∘ (initial 4).port k))
      ((C.four s T).adj k) (C.fourL t U k) := by
  fin_cases k
  · exact zero_moment ν
  · exact C.singleFour_left s hu
  · exact C.levy_seen headPair hu
  · exact ((M.delta_fresh ((initial 4).port 3) hu (i := 3) (by decide)).scale
      (c4 a b t)).changeValue (mul_zero _)
  · exact zero_moment ν

lemma four_law_right (s : Band a b t) (T : Plan a b L) (hu : MeasurableSet U) (k : Slot 4) :
    Moment (iid ν 4) (fun z => score U (z ∘ (terminal 4).port k))
      ((C.four s T).adj k) (if k = 3 then c4 a b t*M.bias U else 0) := by
  fin_cases k
  · exact zero_moment ν
  · exact C.singleFour_right s hu
  · exact C.levy_unseen s headPair ((terminal 4).port 2) hu (by decide) (by decide)
  · exact (M.delta_seen ((terminal 4).port 3) hu).scale (c4 a b t)
  · exact zero_moment ν

end Contact

variable [StandardBorelSpace S] [IsProbabilityMeasure ν] [NullSingletonClass ν]

theorem layer_four (s : Band a b t) (T : Plan a b L) (C : Contact M (rho a b)) :
    ∃ F : Outputs S 4, ∀ U, MeasurableSet U →
      leftErr ν T F U = -(c4 a b t+2*tilt a b)*M.bias U + charge a b*C.bias (frac a b) U ∧
      rightErr ν T F U = c4 a b t*M.bias U := by
  let Z := C.four s T
  obtain ⟨D,r⟩ := realize ν (Z.batch s)
  refine ⟨realized D,fun U hu => ?_⟩
  have v := Z.overall r (initial_terminal 4) (by decide) (b0 T (by decide))
    (fun _ => rfl) sample hu _ (C.four_law_left s T hu)
  have w := Z.overall r (initial_terminal 4).swap (by decide) (a0 T (by decide))
    (fun _ => rfl) (fun _ => ∅) hu _ (C.four_law_right s T hu)
  norm_num [Fin.sum_univ_succ,Contact.fourL] at v w
  exact ⟨v.trans (by ring),w⟩

end Minimum
end FinitePoissonSplitting
