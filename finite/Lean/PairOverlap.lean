module

public import PairBinary

@[expose] public section

/-! # Compensating for a common competing point by an overlap integral -/
open MeasureTheory Set Filter Function IIDCloud PoissonGroups EquivariantThinning.Cube
open UniversalPoisson.Codes
noncomputable section
namespace FinitePoissonSplitting
namespace Pairs
open Roles Trial



variable {S : Type*} [MeasurableSpace S] {ν : Measure S} {s : ℝ}

namespace Binary
variable (D : Binary ν s)

def overlap (x y : S) := 2 * ∫ z, D.T.edge x z * D.T.edge y z ∂ν

lemma overlap_symm (x y) : D.overlap x y = D.overlap y x := by
  unfold overlap
  simp_rw [mul_comm (D.T.edge x _) (D.T.edge y _)]

lemma overlap_off {x y} (ne : D.colors.c x ≠ D.colors.c y) : D.overlap x y = 0 := by
  have e (z) : D.T.edge x z * D.T.edge y z = 0 := by
    by_cases h : D.colors.c x = D.colors.c z
    · exact mul_eq_zero_of_left (D.off _ _ h) _
    · exact mul_eq_zero_of_right _ (D.off _ _ (D.two ne h))
  simp [overlap,e]

lemma overlap_pos (x y) : 0 ≤ D.overlap x y :=
  mul_nonneg (by norm_num) (integral_nonneg fun _ => mul_nonneg (D.T.b _ _).1 (D.T.b _ _).1)

variable [IsProbabilityMeasure ν]

lemma overlap_meas : Measurable (uncurry D.overlap) := by
  have h : Measurable (fun p : (S × S) × S =>
      D.T.edge p.1.1 p.2 * D.T.edge p.1.2 p.2) :=
    (D.T.proj (measurable_fst.comp measurable_fst) measurable_snd).mul
      (D.T.proj (measurable_snd.comp measurable_fst) measurable_snd)
  change Measurable (fun p : S × S => 2 * ∫ z, D.T.edge p.1 z * D.T.edge p.2 z ∂ν)
  exact measurable_const.mul h.stronglyMeasurable.integral_prod_right'.measurable

lemma side_it (G : Graph S) (x : S) : Integrable (G.edge x) ν :=
  G.edge_it (x := fun _ => x) measurable_const measurable_id

lemma product_it (x y) :
    Integrable (fun z => D.T.edge x z * D.T.edge y z) ν :=
  (side_it D.T x).mul_bdd
    (fixed_first D.T.meas y).aestronglyMeasurable
    (ae_of_all _ (D.T.u y))

lemma overlap_high (x y) : D.overlap x y ≤ s := by
  have h : (∫ z, D.T.edge x z * D.T.edge y z ∂ν) ≤ D.T.degree ν x :=
    integral_mono (D.product_it x y) (side_it D.T x)
      fun _ => mul_le_of_le_one_right (D.T.b _ _).1 (D.T.b _ _).2
  unfold overlap
  linarith [D.prob x]

lemma overlap_low {x y} (e : D.colors.c x = D.colors.c y) : 2*s-1 ≤ D.overlap x y := by
  have i : Integrable (fun z => D.T.edge x z + D.T.edge y z) ν :=
    (side_it D.T x).add (side_it D.T y)
  have k : (∫ z, D.T.edge x z + D.T.edge y z - D.colors.unlike.edge x z ∂ν) ≤
      ∫ z, D.T.edge x z * D.T.edge y z ∂ν := by
    refine integral_mono (i.sub (side_it _ _)) (D.product_it x y) (fun z => ?_)
    change D.T.edge x z + D.T.edge y z - D.colors.unlike.edge x z ≤ _
    by_cases h : D.colors.c x = D.colors.c z
    · simp only [D.off _ _ h,D.off _ _ (e.symm.trans h),zero_add,zero_mul]
      linarith [(D.colors.unlike.b x z).1]
    · have l : D.colors.unlike.edge x z = 1 := by simp [Paint.unlike,D.colors.like,h]
      rw [l]
      nlinarith [(D.T.b x z).2,(D.T.b y z).2]
  rw [integral_sub i (side_it _ _),integral_add (side_it _ _) (side_it _ _)] at k
  change D.T.degree ν x + D.T.degree ν y - D.colors.unlike.degree ν x ≤ _ at k
  rw [D.prob x,D.prob y,D.colors.unlike_regular x] at k
  unfold overlap
  norm_num at k
  linarith

lemma overlap_it (x) : Integrable (D.overlap x) ν :=
  EquivariantThinning.Boxes.int_bdd (fixed_first D.overlap_meas x) fun y => by
    rw [Real.norm_eq_abs,abs_of_nonneg (D.overlap_pos x y)]
    exact (D.overlap_high x y).trans D.hi

lemma overlap_mean (x) : (∫ y, D.overlap x y ∂ν) = s^2/2 := by
  have it : Integrable (uncurry (fun y z => D.T.edge x z * D.T.edge y z)) (ν.prod ν) :=
    integral_bdd_mul ((fixed_first D.T.meas x).comp measurable_snd) (fun _ => D.T.u _ _)
      D.T.meas (fun _ => D.T.u _ _)
  have w (z) : (∫ y, D.T.edge x z * D.T.edge y z ∂ν) = D.T.edge x z * (s/2) := by
    have b (y) := D.T.symm y z
    simp_rw [b,integral_const_mul]
    exact congrArg (D.T.edge z x * ·) (D.prob z)
  unfold overlap
  rw [integral_const_mul,integral_integral_swap it]
  simp_rw [w]
  rw [integral_mul_const]
  change 2 * (D.T.degree ν x * _) = _
  rw [D.prob x]
  ring

end Binary

end Pairs
end FinitePoissonSplitting
