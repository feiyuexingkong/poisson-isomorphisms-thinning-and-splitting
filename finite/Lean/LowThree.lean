module

public import LowProjection
public import LowTwo

@[expose] public section

/-! # The three-point rule exactly offsets the uncorrected part of the pair event -/
open MeasureTheory Set Filter Function IIDCloud PoissonGroups
noncomputable section
namespace FinitePoissonSplitting
namespace Minimum
open Trial Arms

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} {a b t : ℝ}
  {U : Set (Cloud S)} {M : Region ν (x a b)}

namespace Contact

variable [MeasurableEq S] [IsProbabilityMeasure ν] [NullSingletonClass ν]
  {D : Decision ν ∅ 3 (Slot 3)} (C : Contact M (rho a b)) {s : Band a b t}

lemma triple_out (R : Implements (C.triple s) D) {J K : Side 3} (H : Partners J K)
    (d : LabelRule S 3) (hu : MeasurableSet U)
    (o : 0 < (K.size 1).val) (p : 0 < (K.size 2).val) :
    outcome ν (P a b 3) (D.respond J d) U =
      (∫ z, C.chooseOne z * score U (z ∘ J.port 1) ∂iid ν 3) +
      (∫ z, C.choosePair z * score U (z ∘ J.port 2) ∂iid ν 3) := by
  rw [outcome,D.response_integral J U d hu,Finset.mul_sum]
  change (∑ k : Fin 4, P a b 3 * D.cell J U k) = _
  rw [Fin.sum_univ_succ,Fin.sum_univ_three]
  change P a b 3*D.cell J U 0 +
    (P a b 3*D.cell J U 1 + P a b 3*D.cell J U 2 + P a b 3*D.cell J U 3) = _
  rw [R.skip H (by decide) hu 0 (fun _ => rfl),R.skip H (by decide) hu 3 (fun _ => rfl),
    zero_add,add_zero]
  rw [R.proper_cell H hu 1 o,R.proper_cell H hu 2 p]
  rfl

lemma errors (T : Plan a b L) (R : Implements (C.triple s) D) (hu : MeasurableSet U) :
    leftErr ν T (realized D) U =
      -(gain a b*diff a b)*M.bias U + price a b*C.bias (frac a b) U ∧
    rightErr ν T (realized D) U = 0 := by
  have v := C.triple_out R (initial_terminal 3) sample hu (by decide) (by decide)
  have u := C.triple_out R (initial_terminal 3).swap (fun _ => ∅) hu (by decide) (by decide)
  rw [(C.choosePair_right s hu).value] at u
  change outcome ν _ _ _ =
    (∫ z, C.chooseOne z * score U (z ∘ Region.back) ∂iid ν 3) + _ at u
  change outcome ν _ _ _ =
    (∫ z, C.chooseOne z * score U (z ∘ Region.front) ∂iid ν 3) +
    (∫ z, C.choosePair z * score U (z ∘ first) ∂iid ν 3) at v
  rw [(C.chooseOne_left s hu).value,(C.choosePair_left s hu).value] at v
  rw [(C.chooseOne_right s hu).value] at u
  simp only [leftErr,rightErr,realized,v,u,target]
  change _ - (∑ k : Fin 4, slice (total a b T.z) 3 k * base ν U (initial 3 |>.size k)) = _ ∧
    _ - (∑ k : Fin 4, slice (total a b T.z) 3 k * base ν U (terminal 3 |>.size k)) = _
  rw [Fin.sum_univ_succ,Fin.sum_univ_three,Fin.sum_univ_succ,Fin.sum_univ_three]
  simp only [small_slice T (by decide : 3 ≤ 5)]
  change _ - (0*base ν U 0 + ((P a b 3 - (gain a b + e a b))*base ν U 1 +
      (gain a b + e a b)*base ν U 2 + 0*base ν U 3)) = _ ∧
    _ - (0*base ν U 3 + ((P a b 3 - (gain a b + e a b))*base ν U 2 +
      (gain a b + e a b)*base ν U 1 + 0*base ν U 0)) = _
  unfold stake
  constructor <;> ring

end Contact

variable [StandardBorelSpace S] [IsProbabilityMeasure ν] [NullSingletonClass ν]

theorem layer_three (s : Band a b t) (T : Plan a b L) (C : Contact M (rho a b)) :
    ∃ F : Outputs S 3, ∀ U, MeasurableSet U →
      leftErr ν T F U = -(gain a b*diff a b)*M.bias U + price a b*C.bias (frac a b) U ∧
      rightErr ν T F U = 0 := by
  obtain ⟨D,R⟩ := realize ν (C.triple s)
  exact ⟨realized D, fun _ hu => C.errors T R hu⟩

end Minimum
end FinitePoissonSplitting
