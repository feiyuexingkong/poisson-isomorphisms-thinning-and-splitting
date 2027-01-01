module

public import TreeWindow

@[expose] public section

/-! # Only finitely many sites and levels have to be tested -/
open Set Function Metric MeasureTheory Filter Bornology
open scoped NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Levels
open Config Sites Clusters

variable {d : ℕ} {r : ℝ≥0} {μ : Measure (Process d)}


variable {w v : State d} {g : Space d ≃ᵢ Space d} {o z : Space d}
    {i j i' j' k : ℕ} {R B : ℝ}

theorem Regular.few [NeZero d] (u : Regular w) (i : ℕ) :
    {k | i ∈ active w k}.Finite := by
  obtain ⟨N,h⟩ := eventually_atTop.1 (u.dies i)
  exact (Set.finite_Iio N).subset (fun k hk => lt_of_not_ge fun l => h k l hk)

def Checks (w : State d) (B R : ℝ) : Prop :=
  B + 1 ≤ R ∧ ∀ i, dist (pt w i) 0 ≤ B+1 →
    ∀ k, i ∈ active w k → Enclosed w R k i

theorem Regular.checks [NeZero d] (u : Regular w) (B : ℝ) :
    ∀ᶠ R in atTop, Checks w B R := by
  have e : ∀ᶠ R in atTop, ∀ i ∈ pt w ⁻¹' closedBall 0 (B+1),
      ∀ k ∈ {k | i ∈ active w k}, Enclosed w R k i := by
    refine (eventually_all_finite (u.limited isBounded_closedBall)).mpr fun i _ => ?_
    exact (eventually_all_finite (u.few i)).mpr fun k _ => u.eventually_enclosed k i
  filter_upwards [eventually_ge_atTop (B+1),e] with R l a
  exact ⟨l,fun i hi => a i (mem_closedBall.mpr hi)⟩

end UniversalPoisson.Levels
