module

public import LowTransfer
public import LowTripleBatch

@[expose] public section

/-! # One-point and two-point projections of the triple rule -/
open MeasureTheory Set Filter Function IIDCloud PoissonGroups
noncomputable section
namespace FinitePoissonSplitting
namespace Minimum
open Trial

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} {a b t : ℝ}
  {U : Set (Cloud S)} [MeasurableEq S] [IsProbabilityMeasure ν]

namespace Region

def front : Port 1 3 := (initial 3).port 1
def back : Port 2 3 := (terminal 3).port 1
def swapBack : Perm 3 := Equiv.swap 1 2

variable (M : Region ν (x a b))

lemma visible_front (s : Band a b t) (hu : MeasurableSet U) :
    Moment (iid ν 3) (fun z => score U (z ∘ front))
      (fun z => clean a b (M.red 0 z) (x a b) (x a b))
      ((stake a b-gain a b)*base ν U 1 - gain a b*diff a b*M.bias U) := by
  have h := (constant_score (ν := ν) front hu (stake a b-gain a b)).minus
    ((M.delta_seen front hu).scale (gain a b*diff a b))
  exact h.changeWeight (fun z => (project_one s _).symm)

lemma clean_front (s : Band a b t) (hu : MeasurableSet U) :
    Moment (iid ν 3) (fun z => score U (z ∘ front))
      (fun z => clean a b (M.red 0 z) (M.red 1 z) (M.red 2 z))
      ((stake a b-gain a b)*base ν U 1 - gain a b*diff a b*M.bias U) := by
  have v := (M.hidden (2 : Fin 3)).score M (i := 0) (j := 0)
    (fun u _ => clean a b u (x a b) 1 - clean a b u (x a b) 0)
    (by decide) (by decide) front hu (by decide) (M.visible_front s hu)
    (G' := fun z => clean a b (M.red 0 z) (x a b) (M.red 2 z))
    (fun _ => average_third _ _ _ _ _)
  exact (M.hidden (1 : Fin 3)).score M (i := 0) (j := 2)
    (fun u w => clean a b u 1 w - clean a b u 0 w)
    (by decide) (by decide) front hu (by decide) v (fun _ => average_second _ _ _ _ _)

def backTest (U : Set (Cloud S)) (i j : Fin 3) (z : Tuple S 3) :=
  clean a b (x a b) (M.red i z) (M.red j z) * score U (z ∘ back)

omit [IsProbabilityMeasure ν] in
lemma back_meas (hu : MeasurableSet U) (i j : Fin 3) :
    Measurable (M.backTest U i j) :=
  (M.binary_meas i j (clean a b (x a b))).mul ((score_meas hu).comp (proj_meas back))

lemma back_int (hu : MeasurableSet U) (i j : Fin 3) :
    Integrable (M.backTest U i j) (iid ν 3) := by
  obtain ⟨c,hc⟩ := M.binary_bound i j (clean a b (x a b))
    (F := fun z => score U (z ∘ back)) (fun _ => score_bound _ _)
  exact Integrable.of_bound (M.back_meas hu i j).aestronglyMeasurable c (ae_of_all _ hc)

lemma back_swap (hu : MeasurableSet U) :
    (∫ z, M.backTest U 2 1 z ∂iid ν 3) = ∫ z, M.backTest U 1 2 z ∂iid ν 3 := by
  have w := perm_integral (ν := ν) (M.back_meas hu 1 2) swapBack
  refine Eq.trans ?_ w
  apply integral_congr_ae
  filter_upwards with z
  have h : perm swapBack z ∘ back = perm (Equiv.swap 0 1) (z ∘ back) := by
    funext i
    fin_cases i <;> rfl
  rw [backTest,backTest,h,score,score,sample_perm]
  rfl

lemma visible_back (s : Band a b t) (hu : MeasurableSet U) :
    Moment (iid ν 3) (fun z => score U (z ∘ back))
      (fun z => clean a b (x a b) (M.red 1 z) (M.red 2 z))
      ((stake a b-gain a b)*base ν U 2) := by
  have g : (∫ z, M.backTest U 1 2 z ∂iid ν 3) + (∫ z, M.backTest U 2 1 z ∂iid ν 3) =
      2*(stake a b-gain a b)*base ν U 2 := by
    rw [← integral_add (M.back_int hu 1 2) (M.back_int hu 2 1)]
    refine Eq.trans ?_ (constant_score back hu (2*(stake a b-gain a b))).value
    apply integral_congr_ae
    filter_upwards with z
    rw [backTest,backTest,← add_mul,project_two s]
  rw [M.back_swap hu] at g
  refine ⟨M.back_int hu 1 2,?_⟩
  change (∫ z, M.backTest U 1 2 z ∂iid ν 3) = _
  linarith

lemma clean_back (s : Band a b t) (hu : MeasurableSet U) :
    Moment (iid ν 3) (fun z => score U (z ∘ back))
      (fun z => clean a b (M.red 0 z) (M.red 1 z) (M.red 2 z))
      ((stake a b-gain a b)*base ν U 2) :=
  (M.hidden (0 : Fin 3)).score M (i := 1) (j := 2)
    (fun v w => clean a b 1 v w - clean a b 0 v w)
    (by decide) (by decide) back hu (by decide) (M.visible_back s hu)
    (fun _ => average_first _ _ _ _ _)

end Region

namespace Contact

variable {M : Region ν (x a b)} (C : Contact M (rho a b))

lemma chooseOne_left (s : Band a b t) (hu : MeasurableSet U) :
    Moment (iid ν 3) (fun z => score U (z ∘ Region.front)) C.chooseOne
      ((stake a b-gain a b)*base ν U 1 - gain a b*diff a b*M.bias U) :=
  (C.replace_hidden first 1).score M (i := 0) (j := 2)
    (hiddenFactor a b) (by decide) (by decide) Region.front hu
    (by decide) (M.clean_front s hu)
    (fun z => remove_right a b _ _ _ _ (M.red_values 0 z) (M.red_values 1 z)
      (C.view_mixed first z))

lemma chooseOne_right (s : Band a b t) (hu : MeasurableSet U) :
    Moment (iid ν 3) (fun z => score U (z ∘ Region.back)) C.chooseOne
      ((stake a b-gain a b)*base ν U 2) :=
  (C.replace_hidden first 0).score M (i := 1) (j := 2)
    (fun v w => hiddenFactor a b (1-v) w) (by decide) (by decide) Region.back hu
    (by decide) (M.clean_back s hu)
    (fun z => remove_left a b _ _ _ _ (M.red_values 0 z) (M.red_values 1 z)
      (C.view_mixed first z))

lemma choosePair_left (s : Band a b t) (hu : MeasurableSet U) :
    Moment (iid ν 3) (fun z => score U (z ∘ first)) C.choosePair
      ((gain a b + e a b)*base ν U 2 + price a b*C.bias (frac a b) U) := by
  have v := (constant_score first hu (e a b)).plus
    ((C.seen first hu (frac a b)).scale (price a b))
  exact v.changeValue (by rw [← s.gain_eq]; ring)

lemma choosePair_right (s : Band a b t) (hu : MeasurableSet U) :
    Moment (iid ν 3) (fun z => score U (z ∘ (terminal 3).port 2)) C.choosePair
      ((gain a b + e a b)*base ν U 1) := by
  let d : Port 1 3 := (terminal 3).port 2
  have v := (constant_score d hu (e a b)).plus
    ((C.unseen first d hu (by decide) (by decide)).scale (price a b))
  exact v.changeValue (by rw [← mul_assoc (rho a b),s.mixed_rate,← s.gain_eq]; ring)

end Contact
end Minimum
end FinitePoissonSplitting
