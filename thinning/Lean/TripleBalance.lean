module

public import TripleCorrection

@[expose] public section

/-!
# Legal outputs and exact product marginals for the triple cycle
-/
open MeasureTheory Set Filter
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Tori
namespace Family
open Flow TV

variable {I S : Type*} [Fintype I] [MeasurableSpace S]
variable (F : Family I S)

variable {F}

lemma Matching.cycle_pos (m : F.Matching) (a : F.FullTest) (x y z) :
    0 ≤ F.cycle x y z := by
  unfold cycle
  split
  · linarith only [(m.delta_range a x y).1]
  split
  · linarith only [(m.delta_range a x y).2,(m.delta_range a x z).2]
  · linarith only [m.gamma_bound a x y,m.gamma_bound a x z]

lemma Matching.cycle_allowed (m : F.Matching) (x y z) (e : F.edge x y) (b : F.edge x z) :
    F.cycle x y z = 0 := by
  rw [← m e b]
  simp [cycle,delta,e,F.edge_ne e]

lemma Matching.cycle_output (m : F.Matching) (a : F.FullTest) (y z) :
    ∑ x, F.w x * F.cycle x y z = 1 := by
  by_cases r : y = z
  · simp only [cycle,ite_eq_left r,mul_add,mul_one,Finset.sum_add_distrib,F.total,m.delta_mean a,add_zero]
  by_cases e : F.edge y z
  · simp only [cycle,ite_eq_right r,ite_eq_left e,mul_sub,mul_one,← mul_div_assoc,
      mul_add,Finset.sum_sub_distrib,← Finset.sum_div,Finset.sum_add_distrib,F.total,m.delta_mean a]
    norm_num
  · simp only [cycle,ite_eq_right r,ite_eq_right e,mul_add,mul_one,← mul_div_assoc,
      Finset.sum_add_distrib,← Finset.sum_div,F.total,F.gamma_mean]
    norm_num

end Family
end Tori
end EquivariantThinning
