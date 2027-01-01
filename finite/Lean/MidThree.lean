module

public import MidOne
public import LayerError

@[expose] public section

/-! # Cancellation of the singleton errors on the three-point layer -/
open MeasureTheory Set Filter Function IIDCloud PoissonGroups Real
noncomputable section
namespace FinitePoissonSplitting
namespace Mid
open Trial

open Minimum (Region zero_moment)
variable {S : Type*} [MeasurableSpace S] {ν : Measure S} {t : ℝ}
  {U : Set (Cloud S)} {D : Decision ν ∅ 3 (Slot 3)}

abbrev Test (ν : Measure S) (t : ℝ) := Mask ν 3 (d t / expTerm t 3)

variable (M : Region ν (red t))

def changeThree (k : Slot 3) (z : Tuple S 3) :=
  if k = 1 then -t*M.delta 0 z else if k = 2 then t*M.delta 2 z else 0

lemma change_meas (k : Slot 3) : Measurable (changeThree M k) := by
  by_cases p : k = 1
  · subst k
    exact measurable_const.mul (M.delta_meas 0)
  by_cases q : k = 2
  · subst k
    exact measurable_const.mul (M.delta_meas 2)
  rw [show changeThree M k = (fun _ => 0) by funext; simp [changeThree,p,q]]
  exact measurable_const

lemma change_sum (z : Tuple S 3) :
    ∑ σ : Perm 3, ∑ k, changeThree M k (perm σ z) = 0 := by
  have f (σ : Perm 3) : ∑ k, changeThree M k (perm σ z) =
      -t*M.delta 0 (perm σ z) + t*M.delta 2 (perm σ z) := by
    norm_num [changeThree,Fin.sum_univ_succ]
  simp only [f,Finset.sum_add_distrib,← Finset.mul_sum,M.delta_perm 0 2]
  ring

def batch (h : Segment t) : Batch S 3 (expTerm t 3) where
  w k z := slice (table t) 3 k + changeThree M k z
  meas k := measurable_const.add (change_meas M k)
  nonneg k z := by
    by_cases p : k = 1
    · subst k
      change 0 ≤ table t 1 2 + -t*M.delta 0 z
      linarith [h.twelve,h.blue_eq,
        mul_le_mul_of_nonneg_left (M.delta_range 0 z).2 h.tp.le]
    by_cases q : k = 2
    · subst k
      change 0 ≤ table t 2 1 + t*M.delta 2 z
      linarith [(axes t).2.2.2.2.2.2.2.2,h.red_eq,
        mul_le_mul_of_nonneg_left (M.delta_range 2 z).1 h.tp.le]
    rw [changeThree,ite_eq_right p,ite_eq_right q,add_zero]
    exact (h.mass 3).nonneg _
  total z := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_add_distrib,(h.mass 3).total,change_sum,
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul,add_zero,num]
  pos := h.ppos _

variable [IsProbabilityMeasure ν] [MeasurableEq S]

lemma change_left (hu : MeasurableSet U) (k : Slot 3) :
    Moment (iid ν 3) (fun z => score U (z ∘ (initial 3).port k))
      (changeThree M k) (if k = 1 then -t*M.bias U else 0) := by
  fin_cases k
  · exact zero_moment ν
  · exact (M.delta_seen ((initial 3).port 1) hu).scale (-t)
  · exact ((M.delta_fresh ((initial 3).port 2) hu (i := 2) (by decide)).scale t).changeValue
      (mul_zero _)
  · exact zero_moment ν

lemma change_right (hu : MeasurableSet U) (k : Slot 3) :
    Moment (iid ν 3) (fun z => score U (z ∘ (terminal 3).port k))
      (changeThree M k) (if k = 2 then t*M.bias U else 0) := by
  fin_cases k
  · exact zero_moment ν
  · exact ((M.delta_fresh ((terminal 3).port 1) hu (i := 0) (by decide)).scale (-t)).changeValue
      (mul_zero _)
  · exact (M.delta_seen ((terminal 3).port 2) hu).scale t
  · exact zero_moment ν

omit [MeasurableEq S] [IsProbabilityMeasure ν] in
lemma first_weight (h : Segment t) (z : Tuple S 3) :
    (batch M h).w (initial 3).all z = d t := by
  change table t 3 0 + 0 = _
  rw [add_zero]
  exact (axes t).2.2.2.2.2.2.1

omit [MeasurableEq S] [IsProbabilityMeasure ν] in
lemma second_weight (h : Segment t) (z : Tuple S 3) :
    (batch M h).w (terminal 3).all z = 0 := by
  change table t 0 3 + 0 = _
  rw [add_zero]
  exact (axes t).2.2.2.2.2.2.2.1

omit [MeasurableEq S] in
def test (h : Segment t) (r : Implements (batch M h) D) : Test ν t :=
  fromEndpoint (Implements.endpoint (initial 3).all (first_weight M h) r) (by decide)
    (h.ppos _) h.frac.1.le h.frac.2.le

variable [NullSingletonClass ν]

lemma left_three (h : Segment t) (r : Implements (batch M h) D) (hu : MeasurableSet U) :
    leftErr ν t (realized D) U = -t*M.bias U + expTerm t 3*(test M h r).excessIntegral U := by
  have e := r.error (initial_terminal 3) sample hu (slice (table t) 3)
    (fun k => if k = 1 then -t*M.bias U else 0) rfl (fun k _ =>
      ((constant_score ((initial 3).port k) hu _).plus (change_left M hu k)).value)
  simp only [leftErr,realized]
  rw [e,left_slot,(axes t).2.2.2.2.2.2.1,D.cell_all _ _ hu,Mask.excessIntegral]
  have w : (test M h r).E = D.event (initial 3).all := rfl
  simp only [w,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  have p := h.ppos 3
  field_simp
  ring

lemma right_three (h : Segment t) (r : Implements (batch M h) D) (hu : MeasurableSet U) :
    rightErr ν t (realized D) U = t*M.bias U := by
  have e := r.error (initial_terminal 3).swap (fun _ => ∅) hu (slice (table t) 3)
    (fun k => if k = 2 then t*M.bias U else 0) rfl (fun k _ =>
      ((constant_score ((terminal 3).port k) hu _).plus (change_right M hu k)).value)
  simp only [rightErr,realized]
  rw [e,right_slot,(axes t).2.2.2.2.2.2.2.1,r.zero_cell _ hu (by decide) (second_weight M h)]
  simp

omit [MeasurableEq S] in
theorem three [StandardBorelSpace S] (h : Segment t) :
    ∃ (F : Outputs S 3) (B : Test ν t), ∀ U, MeasurableSet U →
      leftErr ν t F U = -t*M.bias U + expTerm t 3*B.excessIntegral U ∧
      rightErr ν t F U = t*M.bias U := by
  obtain ⟨D,r⟩ := realize ν (batch M h)
  exact ⟨realized D,test M h r,fun _ hu => ⟨left_three M h r hu,right_three M h r hu⟩⟩

end Mid
end FinitePoissonSplitting
