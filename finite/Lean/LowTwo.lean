module

public import LowMix
public import TripleContest

@[expose] public section

/-! # The exact two-point discrepancies -/
open MeasureTheory Set Filter Function IIDCloud PoissonGroups
noncomputable section
namespace FinitePoissonSplitting
namespace Minimum
open Trial Arms

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} {a b t : ℝ}
  {U : Set (Cloud S)} [MeasurableEq S] [IsProbabilityMeasure ν]

namespace Region
variable (M : Region ν (x a b))

lemma left_one (s : Band a b t) (hu : MeasurableSet U) :
    (∫ z, M.oneWeight z * score U (z ∘ (initial 2).port 1) ∂iid ν 2) =
      w a b*base ν U 1 - (w a b / y a b)*M.bias U := by
  let e : Port 1 2 := (initial 2).port 1
  have h := M.red_blue (i := 1) (j := e 0) (by decide) ((score_meas hu).comp (proj_meas e))
    (fun _ => score_bound _ _) (proj_omits e (by decide)) (M.blue_seen e hu)
  have v := h.changeWeight (k := fun z => M.blue 0 z * M.red 1 z) (fun z => mul_comm _ _)
  refine (v.scale (2*p a b*rho a b)).value.trans ?_
  change _ * (x a b * (y a b * _ - _)) = _
  rw [← mul_assoc,s.pay_left,mul_sub,← mul_assoc,div_mul_cancel₀ _ s.py.ne']

lemma right_one (s : Band a b t) (hu : MeasurableSet U) :
    (∫ z, M.oneWeight z * score U (z ∘ (terminal 2).port 1) ∂iid ν 2) =
      w a b*base ν U 1 + (w a b / x a b)*M.bias U := by
  let e : Port 1 2 := (terminal 2).port 1
  have h := M.blue_red (i := 0) (j := e 0) (by decide) ((score_meas hu).comp (proj_meas e))
    (fun _ => score_bound _ _) (proj_omits e (by decide)) (M.red_seen e hu)
  refine (h.scale (2*p a b*rho a b)).value.trans ?_
  change _ * (y a b * (x a b * _ + _)) = _
  rw [← mul_assoc,s.pay_right,mul_add,← mul_assoc,div_mul_cancel₀ _ s.px.ne']

lemma right_empty (s : Band a b t) (hu : MeasurableSet U) :
    (∫ z, M.twoWeight z * score U (z ∘ (terminal 2).port 2) ∂iid ν 2) =
      u a b*base ν U 0 := by
  let e : Port 0 2 := (terminal 2).port 2
  have m := M.mix_unseen e hu (i := 0) (j := 1) (by decide) (by decide) (by decide)
  have h := ((constant_score (ν := ν) e hu 1).minus (m.scale (rho a b))).scale (p a b)
  refine h.value.trans ?_
  rw [← mul_assoc (rho a b),s.mixed_rate,mul_sub,← mul_assoc (p a b) (frac a b),s.w_eq,w]
  ring

variable {M} {D : Decision ν ∅ 2 (Slot 2)}

lemma left_pair {s : Band a b t} (h : M.SupportedPair D) (R : Implements (M.pairBatch s) D)
    (hu : MeasurableSet U) :
    p a b * D.cell (initial 2) U 2 = u a b * base ν U 2 -
      p a b * (contact h R).bias (frac a b) U := by
  change p a b * D.cell (initial 2) U (initial 2).all = _
  rw [D.cell_all _ _ hu]
  have v := integral_bdd_mul (μ := iid ν 2) (hit_meas (D.event_meas 1)) (hit_norm _)
    (score_meas hu) (score_bound U)
  have e : (∫ z, hit (D.event 2) z * score U z ∂iid ν 2) =
      base ν U 2 - (∫ z, hit (D.event 1) z * score U z ∂iid ν 2) := by
    rw [PoissonGroups.base,← integral_sub (EquivariantThinning.Boxes.int_bdd
      (score_meas hu) (score_bound U)) v]
    apply integral_congr_ae
    filter_upwards [pair_compl h] with z hz
    rw [hz,sub_mul,one_mul]
  change p a b * (∫ z, hit (D.event 2) z * score U z ∂iid ν 2) = _
  have z : (contact h R).E = D.event 1 := rfl
  rw [e,Contact.bias,z,mul_sub (p a b) (∫ z, hit (D.event 1) z * score U z ∂iid ν 2),
    ← mul_assoc (p a b) (frac a b),s.w_eq,w]
  ring

variable [NullSingletonClass ν]

lemma pair_out {s : Band a b t} (R : Implements (M.pairBatch s) D)
    {J K : Side 2} (H : Partners J K) (d : LabelRule S 2) (hu : MeasurableSet U) :
    outcome ν (p a b) (D.respond J d) U = p a b*D.cell J U 1 + p a b*D.cell J U 2 := by
  rw [outcome,D.response_integral J U d hu,Finset.mul_sum,Fin.sum_univ_three,
    R.skip H (by decide) hu 0 (fun _ => rfl),zero_add]

lemma pair_errors {s : Band a b t} (T : Plan a b L)
    (h : M.SupportedPair D) (R : Implements (M.pairBatch s) D)
    (hu : MeasurableSet U) :
    leftErr ν T (realized D) U =
        -(w a b / y a b)*M.bias U - p a b*(contact h R).bias (frac a b) U ∧
    rightErr ν T (realized D) U = (w a b / x a b)*M.bias U := by
  have l := pair_out R (initial_terminal 2) sample hu
  have r := pair_out R (initial_terminal 2).swap (fun _ => ∅) hu
  rw [left_pair h R hu,R.proper_cell (initial_terminal 2) hu 1 (by decide)] at l
  rw [R.proper_cell (initial_terminal 2).swap hu 1 (by decide),
    R.proper_cell (initial_terminal 2).swap hu 2 (by decide)] at r
  change outcome ν (p a b) (D.respond (initial 2) sample) U =
    (∫ z, M.oneWeight z * score U (z ∘ (initial 2).port 1) ∂iid ν 2) + _ at l
  change outcome ν (p a b) (D.respond (terminal 2) (fun _ => ∅)) U =
    (∫ z, M.oneWeight z * score U (z ∘ (terminal 2).port 1) ∂iid ν 2) +
    (∫ z, M.twoWeight z * score U (z ∘ (terminal 2).port 2) ∂iid ν 2) at r
  rw [M.left_one s hu] at l
  rw [M.right_one s hu,M.right_empty s hu] at r
  simp only [leftErr,rightErr,realized,show P a b 2 = p a b from rfl,l,r,target,
    small_slice T (by decide : 2 ≤ 5)]
  rw [Fin.sum_univ_three,Fin.sum_univ_three]
  change _ - (0*base ν U 0 + w a b*base ν U 1 + u a b*base ν U 2) = _ ∧
    _ - (0*base ν U 2 + w a b*base ν U 1 + u a b*base ν U 0) = _
  constructor <;> ring

end Region

omit [MeasurableEq S] in
theorem layer_two [StandardBorelSpace S] [NullSingletonClass ν] (s : Band a b t)
    (T : Plan a b L) (M : Region ν (x a b)) :
    ∃ (F : Outputs S 2) (C : Contact M (rho a b)), ∀ U, MeasurableSet U →
      leftErr ν T F U = -(w a b / y a b)*M.bias U - p a b*C.bias (frac a b) U ∧
      rightErr ν T F U = (w a b / x a b)*M.bias U := by
  obtain ⟨D,R,h⟩ := supported ν (M.pairBatch s)
  exact ⟨realized D,Region.contact h R,fun _ hu => Region.pair_errors T h R hu⟩

end Minimum
end FinitePoissonSplitting
