module

public import BinaryWeight

@[expose] public section

/-! # Uniformity of the selected pair on the entire allowed event -/
open MeasureTheory Set Filter Function IIDCloud PoissonGroups EquivariantThinning.Cube
open UniversalPoisson.Codes
noncomputable section
namespace FinitePoissonSplitting
namespace Pairs
open Roles Trial



variable {S : Type*} [MeasurableSpace S] {ν : Measure S} {s : ℝ}
namespace Binary
variable (D : Binary ν s) [IsProbabilityMeasure ν]

lemma edge_sum (x y) :
    Integrable (fun z => D.T.edge x z + D.T.edge y z) ν :=
  (side_it _ _).add (side_it _ _)

lemma degree_sum (x y) : (∫ z, D.T.edge x z + D.T.edge y z ∂ν) = s := by
  rw [integral_add (side_it _ _) (side_it _ _)]
  change D.T.degree ν x + D.T.degree ν y = _
  rw [D.prob x,D.prob y]
  ring

lemma cross_mean (x y) : (∫ z, D.cross x y z ∂ν) = reward s * D.T.edge x y := by
  have l : Integrable (fun z => (D.T.edge x z + D.T.edge y z)/2) ν := (D.edge_sum x y).div_const _
  unfold cross
  rw [integral_const_mul,integral_sub (integrable_const _) l,integral_const,probReal_univ,
    one_smul,integral_div,D.degree_sum,← D.paid]
  ring

omit [IsProbabilityMeasure ν] in
lemma same_mean (x) : (∫ z, D.colors.same.edge x z ∂ν) = 1/2 := by
  simpa [Graph.degree] using D.colors.same_regular x

lemma union_mean (x y) : (∫ z, D.unionRate x y z ∂ν) = s - D.overlap x y /2 := by
  unfold unionRate overlap
  rw [integral_sub (D.edge_sum x y) (D.product_it x y),D.degree_sum]
  ring

lemma adjusted_mean (x y) : (∫ z, (D.unionRate x y z +
    D.colors.same.edge x z * D.overlap x y - (D.overlap x z + D.overlap y z)/2) ∂ν) =
    s*(1-s/2) := by
  have u : Integrable (D.unionRate x y) ν := (D.edge_sum x y).sub (D.product_it x y)
  have a : Integrable (fun z => D.colors.same.edge x z * D.overlap x y) ν :=
    (side_it _ _).mul_const _
  have b : Integrable (fun z => D.unionRate x y z + D.colors.same.edge x z * D.overlap x y) ν :=
    u.add a
  have d : Integrable (fun z => (D.overlap x z + D.overlap y z)/2) ν :=
    ((D.overlap_it x).add (D.overlap_it y)).div_const _
  rw [integral_sub b d,integral_add u a,D.union_mean,integral_mul_const,D.same_mean,
    integral_div,integral_add (D.overlap_it x) (D.overlap_it y),D.overlap_mean,D.overlap_mean]
  ring

lemma own_mean (x y) : (∫ z, D.own x y z ∂ν) = reward s := by
  have u : Integrable (D.unionRate x y) ν := (D.edge_sum x y).sub (D.product_it x y)
  have a : Integrable (fun z => 2 * D.colors.same.edge x z) ν :=
    (side_it _ _).const_mul _
  have b : Integrable (fun z => 3-2*D.colors.same.edge x z) ν :=
    (integrable_const _).sub a
  have d : Integrable (fun z => scale s * (D.unionRate x y z +
      D.colors.same.edge x z * D.overlap x y - (D.overlap x z + D.overlap y z)/2)) ν :=
    ((u.add ((side_it _ _).mul_const _)).sub
      (((D.overlap_it x).add (D.overlap_it y)).div_const _)).const_mul _
  have h : reward s * (1+s) = 2 := div_mul_cancel₀ _ (by linarith [D.lo])
  unfold own
  rw [integral_sub b d,integral_sub (integrable_const _) a,integral_const_mul,integral_const_mul,
    integral_const,probReal_univ,one_smul,D.same_mean,D.adjusted_mean]
  linear_combination -h - s * D.paid

lemma normalized (x y) : (∫ z, D.choose x y z ∂ν) =
    reward s + -reward s * D.blocked.edge x y := by
  by_cases e : D.colors.c x = D.colors.c y
  · simp only [choose,D.own_mean,blocked,Paint.unlike,D.colors.like,e,ite_true,
      D.off _ _ e]
    ring
  · simp only [choose,ite_eq_right e,D.cross_mean,blocked,Paint.unlike,D.colors.like]
    ring

def option : Choice ν D.blocked ((1-s)/2) (reward s) (-reward s) where
  W := D.choose
  regular := D.blocked_regular
  meas := D.choose_meas
  nonneg := D.choose_nonneg
  symmetric := D.choose_symm
  balance := D.balance
  mass := by
    have h : reward s * (1+s) = 2 := div_mul_cancel₀ _ (by linarith [D.lo])
    linarith
  law := D.normalized

end Binary

end Pairs
end FinitePoissonSplitting
