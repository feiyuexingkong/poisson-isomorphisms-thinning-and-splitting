module

public import ClusterScale

@[expose] public section

/-!
# Explicit configurations with stable labels, in dimension at least two
-/
open Set Function Metric InnerProductSpace
open scoped RealInnerProductSpace
noncomputable section
namespace UniversalPoisson.Clusters
open Frames

variable {d : ℕ} (h : 2 ≤ d)

def axisIndex (h : 2 ≤ d) (i : Fin (arms d)) : Fin d :=
  i.castLE (max_le le_rfl h)

def spike (h : 2 ≤ d) : Tuple d :=
  Fin.cons (0 : Space d) fun i =>
    radius (d := d) i.succ • EuclideanSpace.basisFun (Fin d) ℝ (axisIndex h i)

theorem spike_zero : spike h 0 = 0 := Fin.cons_zero _ _

theorem spike_succ (i : Fin (arms d)) :
    spike h i.succ =
      radius (d := d) i.succ • EuclideanSpace.basisFun (Fin d) ℝ (axisIndex h i) :=
  Fin.cons_succ _ _ _

theorem spike_norm (i : Vertex d) : ‖spike h i‖ = radius i := by
  cases i using Fin.cases with
  | zero => rw [spike_zero,norm_zero,radius_zero]
  | succ i =>
    rw [spike_succ,norm_smul,Real.norm_eq_abs,abs_of_nonneg (radius_nn _),
      (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.norm_eq_one,mul_one]

theorem spike_perp (i j : Vertex d) (ij : i < j) : ⟪spike h i,spike h j⟫ = 0 := by
  cases i using Fin.cases with
  | zero => rw [spike_zero,inner_zero_left]
  | succ i =>
    cases j using Fin.cases with
    | zero => exact (Fin.not_lt_zero _ ij).elim
    | succ j =>
      have n : axisIndex h i ≠ axisIndex h j := by
        intro e
        have z : i.val = j.val := congrArg (@Fin.val d) e
        exact (Fin.succ_lt_succ_iff.mp ij).ne (Fin.ext z)
      rw [spike_succ,spike_succ,real_inner_smul_left,real_inner_smul_right,
        (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.inner_eq_zero n,mul_zero,mul_zero]

theorem spike_ind : LinearIndependent ℝ (edges (spike h)) := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let r (i : Fin d) : ℝˣ :=
    Units.mk0 (radius (idx i)) (radius_pos (Fin.succ_pos _)).ne'
  have e : edges (spike h) = r • (⇑b) := by
    funext i
    unfold edges idx
    rw [spike_succ,spike_zero,sub_zero]
    rfl
  rw [e]
  exact b.orthonormal.linearIndependent.units_smul r

theorem spike_good : Good (spike h) := by
  have a (i j : Vertex d) (ij : i < j) :
      dist (spike h i) (spike h j)^2 = radius i^2 + radius j^2 := by
    rw [dist_eq_norm,norm_sub_sq_real,spike_perp h _ _ ij,spike_norm,spike_norm,mul_zero,sub_zero]
  have b (i j : Vertex d) (ij : i < j) : spike h i ≠ spike h j := by
    intro e
    have n := a i j ij
    rw [e,dist_self] at n
    nlinarith [sq_pos_of_pos (radius_pos (lt_of_le_of_lt (Fin.zero_le i) ij)),
      sq_nonneg (radius i)]
  refine ⟨(super_rank a).shape ?_ ?_ ?_,spike_ind h⟩
  · unfold arms; omega
  · intro i j e
    exact le_antisymm (le_of_not_gt (fun lt => b j i lt e.symm))
      (le_of_not_gt (fun lt => b i j lt e))
  · intro i
    change dist (spike h i) (spike h 0) < 1/8
    rw [spike_zero,dist_zero_right,spike_norm]
    exact radius_small i

end UniversalPoisson.Clusters
