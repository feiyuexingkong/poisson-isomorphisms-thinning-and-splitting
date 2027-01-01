module

public import LowShift

@[expose] public section

/-! # The fifth layer transfers a singleton bias between the two colors -/
open MeasureTheory Set Filter Function IIDCloud PoissonGroups
noncomputable section
namespace FinitePoissonSplitting
namespace Minimum
open Trial Arms

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} {a b t : ℝ}
  {U : Set (Cloud S)}

namespace Region

variable (M : Region ν (x a b))

def deltaFive (t : ℝ) (k : Slot 5) (z : Tuple S 5) :=
  if k = 1 then -c5 t*M.delta 0 z else if k = 4 then c5 t*M.delta 4 z else 0

def five (s : Band a b t) (T : Plan a b L) : Shift S T 5 where
  adj := M.deltaFive t
  meas k := by
    by_cases h : k = 1
    · subst k
      exact measurable_const.mul (M.delta_meas 0)
    by_cases e : k = 4
    · subst k
      exact measurable_const.mul (M.delta_meas 4)
    rw [show M.deltaFive t k = (fun _ => 0) by funext z; simp [deltaFive,h,e]]
    exact measurable_const
  balance z := by
    change (∑ π : Perm 5, ∑ k : Fin 6, M.deltaFive t k (perm π z)) = 0
    rw [show (fun w => ∑ k : Fin 6, M.deltaFive t k (perm w z)) =
      (fun w => -c5 t*M.delta 0 (perm w z) + c5 t*M.delta 4 (perm w z)) by
        funext w; norm_num [Fin.sum_univ_succ,deltaFive]]
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
    rw [M.delta_perm 0 4]
    ring
  pos k z := by
    by_cases h : k = 1
    · subst k
      rw [small_slice T (by decide)]
      change 0 ≤ r4 a b T.z + -c5 t*M.delta 0 z
      have v : M.delta 0 z ≤ y a b := (M.delta_range _ _).2
      linarith [mul_le_mul_of_nonneg_left v s.c5_min,s.c5_y,s.r4_low T]
    by_cases e : k = 4
    · subst k
      rw [small_slice T (by decide)]
      change 0 ≤ q4 a b T.z + c5 t*M.delta 4 z
      linarith [mul_le_mul_of_nonneg_left (M.delta_range 4 z).1 s.c5_min,
        s.c5_x,s.q4_low T]
    simp only [deltaFive,ite_eq_right h,ite_eq_right e,add_zero]
    exact (s.mass T 5).nonneg _

variable [MeasurableEq S] [IsProbabilityMeasure ν]

lemma five_law_left (s : Band a b t) (T : Plan a b L) (hu : MeasurableSet U) (k : Slot 5) :
    Moment (iid ν 5) (fun z => score U (z ∘ (initial 5).port k))
      ((M.five s T).adj k) (if k = 1 then -c5 t*M.bias U else 0) := by
  by_cases h : k = 1
  · subst k
    exact (M.delta_seen ((initial 5).port 1) hu).scale _
  by_cases l : k = 4
  · subst k
    exact ((M.delta_fresh ((initial 5).port 4) hu (i := 4) (by decide)).scale
      (c5 t)).changeValue (mul_zero _)
  change Moment _ _ (M.deltaFive t k) _
  rw [show M.deltaFive t k = (fun _ => 0) by funext z; simp [deltaFive,h,l],
    ite_eq_right h]
  exact zero_moment ν

lemma five_law_right (s : Band a b t) (T : Plan a b L) (hu : MeasurableSet U) (k : Slot 5) :
    Moment (iid ν 5) (fun z => score U (z ∘ (terminal 5).port k))
      ((M.five s T).adj k) (if k = 4 then c5 t*M.bias U else 0) := by
  by_cases h : k = 4
  · subst k
    exact (M.delta_seen ((terminal 5).port 4) hu).scale _
  by_cases l : k = 1
  · subst k
    exact ((M.delta_fresh ((terminal 5).port 1) hu (i := 0) (by decide)).scale
      (-c5 t)).changeValue (mul_zero _)
  change Moment _ _ (M.deltaFive t k) _
  rw [show M.deltaFive t k = (fun _ => 0) by funext z; simp [deltaFive,h,l],
    ite_eq_right h]
  exact zero_moment ν

end Region

variable [StandardBorelSpace S] [IsProbabilityMeasure ν] [NullSingletonClass ν]

theorem layer_five (s : Band a b t) (T : Plan a b L) (M : Region ν (x a b)) :
    ∃ F : Outputs S 5, ∀ U, MeasurableSet U →
      leftErr ν T F U = -c5 t*M.bias U ∧ rightErr ν T F U = c5 t*M.bias U := by
  let Z := M.five s T
  obtain ⟨D,r⟩ := realize ν (Z.batch s)
  refine ⟨realized D,fun U hu => ?_⟩
  have v := Z.overall r (initial_terminal 5) (by decide) (b0 T (by decide))
    (fun _ => rfl) sample hu _ (M.five_law_left s T hu)
  have w := Z.overall r (initial_terminal 5).swap (by decide) (a0 T (by decide))
    (fun _ => rfl) (fun _ => ∅) hu _ (M.five_law_right s T hu)
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true] at v w
  exact ⟨v,w⟩

end Minimum
end FinitePoissonSplitting
