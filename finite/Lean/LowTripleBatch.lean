module

public import LowTriple
public import LowPairBatch

@[expose] public section

/-! # A weighted triple with an exact total over all labelings -/
open MeasureTheory Set Filter Function IIDCloud PoissonGroups
noncomputable section
namespace FinitePoissonSplitting
namespace Minimum
open Trial Arms

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} {a b t : ℝ}
  {M : Region ν (x a b)}

namespace Contact

def first : Port 2 3 := (initial 3).port 2
def swapFirst : Perm 3 := Equiv.swap 0 1
def cycle : Perm 3 := (Equiv.swap 0 1)*(Equiv.swap 1 2)

variable (C : Contact M (rho a b))

def chooseOne (z : Tuple S 3) :=
  raw a b (M.red 0 z) (M.red 1 z) (M.red 2 z) (C.view first z)

def choosePair (z : Tuple S 3) := e a b + price a b*C.view first z

def tripleWeight (k : Slot 3) (z : Tuple S 3) :=
  if k = 1 then C.chooseOne z else if k = 2 then C.choosePair z else 0

def twiceMass (M : Region ν (x a b)) (z : Tuple S 3) :=
  2*stake a b*mono (M.red 0 z) (M.red 1 z) (M.red 2 z) +
  3*stake a b*unlike (M.red 0 z) (M.red 1 z) + 2*e a b

lemma swap_total (z : Tuple S 3) :
    C.chooseOne z + C.chooseOne (perm swapFirst z) +
      (C.choosePair z + C.choosePair (perm swapFirst z)) = twiceMass M z := by
  have h := opposite a b (M.red 0 z) (M.red 1 z) (M.red 2 z) (C.view first z)
    (C.view_mixed first z)
  unfold chooseOne choosePair twiceMass
  rw [C.view_flip first z swapFirst (by decide) (by decide)]
  change raw _ _ _ _ _ _ + raw a b (M.red 1 z) (M.red 0 z) (M.red 2 z) _ + _ = _
  linarith

lemma cycle_total (M : Region ν (x a b)) (z : Tuple S 3) :
    twiceMass M z + twiceMass M (perm cycle z) + twiceMass M (perm (cycle*cycle) z) =
      6*P a b 3 := by
  let u := M.red 0 z
  let v := M.red 1 z
  let w := M.red 2 z
  change (2*stake a b*mono u v w + 3*stake a b*unlike u v + 2*e a b) +
    (2*stake a b*mono v w u + 3*stake a b*unlike v w + 2*e a b) +
    (2*stake a b*mono w u v + 3*stake a b*unlike w u + 2*e a b) = _
  have p : stake a b = P a b 3 - e a b := rfl
  linarith [rotations a b u v w]

lemma triple_total (z : Tuple S 3) :
    (∑ k, ∑ π : Perm 3, C.tripleWeight k (perm π z)) = num 3*P a b 3 := by
  have v := Finset.sum_congr (s₁ := (Finset.univ : Finset (Perm 3))) rfl
    (fun π _ => C.swap_total (perm π z))
  have w := Finset.sum_congr (s₁ := (Finset.univ : Finset (Perm 3))) rfl
    (fun π _ => cycle_total M (perm π z))
  simp only [Finset.sum_add_distrib,permutation_sum,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul] at v w
  change (∑ k : Fin 4, ∑ π : Perm 3, C.tripleWeight k (perm π z)) = _
  rw [Fin.sum_univ_succ,Fin.sum_univ_three]
  norm_num [tripleWeight]
  unfold num
  linarith

lemma chooseOne_meas : Measurable C.chooseOne := by
  have r := M.red_meas (0 : Fin 3)
  have v := M.red_meas (1 : Fin 3)
  have w := M.red_meas (2 : Fin 3)
  have h := C.view_meas first
  unfold chooseOne raw mono act weightBlue weightRed
  fun_prop

def triple (s : Band a b t) : Batch S 3 (P a b 3) where
  w := C.tripleWeight
  meas k := by
    by_cases h : k = 1
    · subst k
      exact C.chooseOne_meas
    by_cases l : k = 2
    · subst k
      exact measurable_const.add (measurable_const.mul (C.view_meas first))
    rw [show C.tripleWeight k = (fun _ => 0) by funext z; simp [tripleWeight,h,l]]
    exact measurable_const
  nonneg k z := by
    unfold tripleWeight
    split
    · exact raw_nonneg s (M.red_values _ _) (M.red_values _ _) (M.red_values _ _)
        (C.view_bounds _ _).2
    split
    · exact add_nonneg (e_nonneg _ _) (mul_nonneg s.price_lo (C.view_bounds _ _).1)
    · exact le_rfl
  total := C.triple_total
  pos := expTerm_pos s.pl _

end Contact
end Minimum
end FinitePoissonSplitting
