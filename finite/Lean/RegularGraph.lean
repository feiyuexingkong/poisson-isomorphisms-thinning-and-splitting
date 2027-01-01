module

public import PairBound

@[expose] public section

/-! # A regular pair event and a three-point choice rule -/
open MeasureTheory Set Filter Function IIDCloud PoissonGroups EquivariantThinning.Cube
open UniversalPoisson.Codes
noncomputable section
namespace FinitePoissonSplitting
namespace Pairs
open Roles Trial



variable {S : Type*} [MeasurableSpace S] {ν : Measure S}
    {E : Graph S} {r a b : ℝ}

def Regular (ν : Measure S) (E : Graph S) (r : ℝ) := ∀ x, E.degree ν x = r

def wt (W : S → S → S → ℝ) (z : Tuple S 3) := W (z 0) (z 1) (z 2)

structure Choice (ν : Measure S) (E : Graph S) (r a b : ℝ) where
  W : S → S → S → ℝ
  regular : Regular ν E r
  meas : Measurable (wt W)
  nonneg : ∀ x y z, 0 ≤ W x y z
  symmetric : ∀ x y z, W x y z = W y x z
  balance : ∀ x y z, W x y z + W y z x + W z x y = 3
  mass : a + b*r = 1
  law : ∀ x y, (∫ z, W x y z ∂ν) = a + b*E.edge x y

def rotate : Perm 3 := Equiv.swap 0 1 * Equiv.swap 1 2

lemma rot_zero : rotate 0 = 1 := by decide
lemma rot_one : rotate 1 = 2 := by decide
lemma rot_two : rotate 2 = 0 := by decide

namespace Choice
variable (D : Choice ν E r a b)

lemma bound (z : Tuple S 3) : ‖wt D.W z‖ ≤ 3 := by
  rw [wt,Real.norm_eq_abs,abs_of_nonneg (D.nonneg _ _ _)]
  linarith [D.nonneg (z 1) (z 2) (z 0),D.nonneg (z 2) (z 0) (z 1),D.balance (z 0) (z 1) (z 2)]

lemma cyclic (z : Tuple S 3) :
    wt D.W z + wt D.W (perm rotate z) + wt D.W (perm rotate (perm rotate z)) = 3 := by
  simp only [wt,perm,comp_apply,rot_zero,rot_one,rot_two]
  exact D.balance _ _ _

lemma orbit (z : Tuple S 3) : ∑ π : Perm 3, wt D.W (perm π z) = num 3 := by
  have e₁ := Equiv.sum_comp (Equiv.mulRight rotate) (fun π : Perm 3 => wt D.W (perm π z))
  have e₂ := Equiv.sum_comp (Equiv.mulRight (rotate * rotate))
    (fun π : Perm 3 => wt D.W (perm π z))
  have h := Finset.sum_congr (s₁ := (Finset.univ : Finset (Perm 3))) rfl
    (fun π _ => D.cyclic (perm π z))
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul] at h
  change _ = _
  have s : (∑ π : Perm 3, wt D.W (perm rotate (perm π z))) =
      ∑ π : Perm 3, wt D.W (perm π z) := e₁
  have t : (∑ π : Perm 3, wt D.W (perm rotate (perm rotate (perm π z)))) =
      ∑ π : Perm 3, wt D.W (perm π z) := e₂
  rw [s,t] at h
  unfold num
  linarith

variable [IsProbabilityMeasure ν]

lemma pair_average {g : Tuple S 2 → ℝ} (mg : Measurable g) (bg : ∀ z, ‖g z‖ ≤ 1) :
    (∫ z, wt D.W z * g ![z 0,z 1] ∂iid ν 3) =
      a * (∫ x, g x ∂iid ν 2) + b * ∫ x, E.paired x * g x ∂iid ν 2 := by
  have it := Integrable.of_bound (μ := iid ν 3) D.meas.aestronglyMeasurable 3
      (ae_of_all _ D.bound)
  have ix : Integrable (fun z => wt D.W z * g ![z 0,z 1]) (iid ν 3) :=
    it.mul_bdd (mg.comp (one_edge (measurable_pi_apply _) (measurable_pi_apply _))).aestronglyMeasurable
      (ae_of_all _ fun _ => bg _)
  have l (x : Tuple S 2) :
      (∫ z, wt D.W ![x 0,x 1,z] * g ![x 0,x 1] ∂ν) =
        a * g x + b * (E.paired x * g x) := by
    change (∫ z, D.W (x 0) (x 1) z * g ![x 0,x 1] ∂ν) = _
    rw [two_eta,integral_mul_const,D.law,Graph.paired]
    ring
  rw [three ix]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,l]
  have i := EquivariantThinning.Boxes.int_bdd (μ := iid ν 2) mg bg
  have j : Integrable (fun x => E.paired x * g x) (iid ν 2) :=
    E.pair_it.mul_bdd mg.aestronglyMeasurable (ae_of_all _ bg)
  rw [integral_add (i.const_mul _) (j.const_mul _),integral_const_mul,integral_const_mul]

end Choice

end Pairs
end FinitePoissonSplitting
