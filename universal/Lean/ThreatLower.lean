module

public import Opposing
public import Sparse

@[expose] public section

/-! # The remote branching event has probability at least a constant over volume -/
open Set Function Metric MeasureTheory Filter Bornology
open scoped NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Levels
open Config Sites Clusters

variable {d : ℕ} {r : ℝ≥0} {μ : Measure (Process d)}


open Codes Tree.Forest

variable {w v : State d} {g : Space d ≃ᵢ Space d} {o z : Space d}
    {i j i' j' k : ℕ} {R B : ℝ}

variable [NeZero d]

theorem threat_lower (P : Poisson volume r μ) (hr : 0 < r) :
    ∃ L : ℝ, 0 < L ∧ ∀ R : ℝ, 100 ≤ R → 400*d ≤ R →
      L / R^d ≤ (law μ).real (threat d R) := by
  have := P.prob
  have h : 0 < μ.real (hit 0) :=
    ENNReal.toReal_pos (hit_positive P hr _).ne' (measure_ne_top _ _)
  have hd : 0 < (d:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  refine ⟨(1 / ((400:ℝ)*d)^d)^2 * ((1/416^d)^3/2 * μ.real (hit 0)^3),
    by positivity,fun R l g => ?_⟩
  have hR : 0 < R := by linarith
  obtain ⟨k,u,v⟩ := choose_sparse d l
  obtain ⟨m,p,q⟩ := choose_grid d g
  obtain ⟨a,b,i,j,f⟩ := opposing_grids p l
  refine le_trans ?_ (grid_sum P hr i j f l u)
  calc
    _ = ((R/(400*d))^d)^2 * ((1/(416*R)^d)^3/2 * μ.real (hit 0)^3) := by
      rw [div_pow R,mul_pow (416:ℝ)]
      field_simp
    _ ≤ _ := by gcongr

end UniversalPoisson.Levels
