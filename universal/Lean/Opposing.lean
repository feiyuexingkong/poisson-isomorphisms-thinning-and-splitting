module

public import GridSum

@[expose] public section

/-! # Two packs of trials in opposite distant regions -/
open Set Function Metric MeasureTheory Filter Bornology
open scoped NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Levels
open Config Sites Clusters

variable {d : ℕ} {r : ℝ≥0} {μ : Measure (Process d)}


open Codes Tree.Forest

variable {w v : State d} {g : Space d ≃ᵢ Space d} {o z : Space d}
    {i j i' j' k : ℕ} {R B : ℝ}

variable [NeZero d] {m : ℕ}

theorem side_grid (l : (100:ℝ)*d*m ≤ R/2) (o : Space d) (h : dist o 0 = 7*R/2) :
    ∃ p : Fin (m^d) → Space d, Separated p R ∧ ∀ i, dist (p i) o ≤ R/2 := by
  obtain ⟨x,u,v⟩ := grid_packing d m o
  have f (i : Fin (m^d)) : dist (x i.val) o ≤ R/2 := (v _ i.isLt).trans l
  refine ⟨fun i => x i.val,⟨fun i => ?_,?_⟩,f⟩
  · constructor <;>
      linarith [f i,dist_triangle (x i.val) o 0,dist_triangle o (x i.val) 0,dist_comm o (x i.val)]
  intro i j n
  rcases lt_or_gt_of_ne n with a|a
  · exact u _ _ a
  rw [dist_comm]
  exact u _ _ a

theorem opposing_grids (l : (100:ℝ)*d*m ≤ R/2) (h : 100 ≤ R) :
    ∃ p q : Fin (m^d) → Space d, Separated p R ∧ Separated q R ∧
      ∀ i j, 100 ≤ dist (p i) (q j) := by
  let o : Space d := EuclideanSpace.single 0 (7*R/2)
  have t : dist o 0 = 7*R/2 := by
    rw [dist_zero_right]
    simp [o]
    linarith
  have nt : dist (-o) 0 = 7*R/2 := by simpa using t
  obtain ⟨p,a,b⟩ := side_grid l o t
  obtain ⟨q,u,v⟩ := side_grid l (-o) nt
  have far : dist o (-o) = 7*R := by
    rw [dist_eq_norm,sub_neg_eq_add,← two_smul ℝ o,norm_smul,Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0:ℝ) < 2),← dist_zero_right o,t]
    ring
  refine ⟨p,q,a,u,fun i j => ?_⟩
  linarith [b i,v j,dist_triangle o (p i) (-o),dist_triangle (p i) (q j) (-o),
    dist_comm o (p i)]

end UniversalPoisson.Levels
