module

public import FeasibleParameters
public import ProportionLimit

@[expose] public section

/-!
# The feasible sets of Theorem 10.2 and their Lebesgue lengths
-/
open MeasureTheory Set Filter IIDCloud
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Tori.Circles
open Counts TV Bands

variable {m k : ℕ} {a b : ℝ}

open scoped Topology

theorem measurable_feasible (hm : 2 ≤ m) (a : ℝ) :
    NullMeasurableSet (feasible hm a) volume :=
  Retention.feasible_measurable _ _ _ _

theorem measurable_menu (m : ℕ) (a : ℝ) : NullMeasurableSet (menu m a) volume := by
  unfold menu
  split
  · exact measurable_feasible _ _
  · exact nullMeasurableSet_empty

/-- Theorem 10.2. The positive intensities may approach zero at any rate.
The number of labels can follow any diverging sequence. -/
theorem target_proportions {N : ℕ → ℕ} {A : ℕ → ℝ}
    (hm : Tendsto N atTop atTop) (ha : Tendsto A atTop (𝓝[>] 0)) :
    (∀ n, NullMeasurableSet (menu (N n) (A n)) volume) ∧
    (∀ x : ℝ, Tendsto (fun i => N i * A i) atTop (𝓝 x) →
      Tendsto (fun i => volume.real (menu (N i) (A i)) / U (A i)) atTop
        (𝓝 (min 1 (1/2+x/6))) ∧ (3 < x → MergedLimit N A)) ∧
    (Tendsto (fun i => N i * A i) atTop atTop →
      Tendsto (fun i => volume.real (menu (N i) (A i)) / U (A i)) atTop (𝓝 1) ∧
        MergedLimit N A) :=
  ⟨fun _ => measurable_menu _ _,fun _ => finite_limit hm ha,infinite_limit hm ha⟩

end Tori.Circles
end EquivariantThinning
