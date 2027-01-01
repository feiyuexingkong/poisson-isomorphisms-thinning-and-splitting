module

public import ClusterAxes

@[expose] public section

/-! # Existence of a good tuple, including the one-dimensional case -/
open Set Function Metric InnerProductSpace
noncomputable section
namespace UniversalPoisson.Clusters

def height1 (i : Fin 3) : ℝ :=
  if i.val = 0 then 0 else if i.val = 1 then 1/32 else -(2/32)

theorem height1_ranked : Ranked height1 := by
  intro i j k l ij kl rank
  rw [Real.dist_eq,Real.dist_eq]
  have e : (i.val = 0 ∧ j.val = 1 ∧ k.val = 0 ∧ l.val = 2) ∨
      (i.val = 0 ∧ j.val = 1 ∧ k.val = 1 ∧ l.val = 2) ∨
      (i.val = 0 ∧ j.val = 2 ∧ k.val = 1 ∧ l.val = 2) := by omega
  rcases e with ⟨a,b,c,f⟩|⟨a,b,c,f⟩|⟨a,b,c,f⟩ <;> norm_num [height1,a,b,c,f]

theorem height1_inj : Injective height1 := by
  intro i j e
  unfold height1 at e
  split_ifs at e <;> norm_num at e <;> omega

theorem height1_small (i : Fin 3) : dist (height1 i) (height1 0) < 1/8 := by
  rw [Real.dist_eq]
  simp only [height1,Fin.val_zero,ite_true]
  split_ifs <;> norm_num

def line (i : Vertex 1) : Space 1 :=
  height1 i • EuclideanSpace.basisFun (Fin 1) ℝ 0

theorem line_dist (i j : Fin 3) :
    dist (line i) (line j) = dist (height1 i) (height1 j) := by
  rw [dist_eq_norm,line,line,← sub_smul,norm_smul,
    (EuclideanSpace.basisFun (Fin 1) ℝ).orthonormal.norm_eq_one,mul_one,dist_eq_norm]

theorem line_good : Good line := by
  have a : Ranked line := by
    intro i j k l ij kl e
    exact (line_dist i j).trans_lt
      ((height1_ranked i j k l ij kl e).trans_eq (line_dist k l).symm)
  have b : Injective line := by
    intro i j e
    apply height1_inj
    rw [← dist_eq_zero,← line_dist,e,dist_self]
  refine ⟨a.shape (by decide) b (fun i => (line_dist i 0).trans_lt (height1_small i)),?_⟩
  rw [linearIndependent_unique_iff]
  exact sub_ne_zero.mpr (b.ne (Fin.succ_ne_zero _))

theorem exists_good (d : ℕ) [NeZero d] : ∃ p : Tuple d, Good p := by
  by_cases h : 2 ≤ d
  · exact ⟨_,spike_good h⟩
  · have : d = 1 := by have := NeZero.ne d; omega
    subst d
    exact ⟨_,line_good⟩

end UniversalPoisson.Clusters
