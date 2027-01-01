module

public import ChildAgreement

@[expose] public section

/-! # A finite certificate for the entire descendant tree -/
open Set Function Metric MeasureTheory Filter Bornology
open scoped NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Levels
open Config Sites Clusters

variable {d : ℕ} {r : ℝ≥0} {μ : Measure (Process d)}


variable {w v : State d} {g : Space d ≃ᵢ Space d} {o z : Space d}
    {i j i' j' k : ℕ} {R B : ℝ}

/-- A radius certificate for a single ownership comparison. -/
def Guarded (w : State d) (R : ℝ) (k i : ℕ) : Prop :=
  ∃ B : ℝ, 0 < B ∧ Certified (live w (rate d k)) (pt w i) B ∧
    2*B + dist (pt w i) 0 ≤ R

/-- Only actual children need certificates. -/
def Enclosed (w : State d) (R : ℝ) : ℕ → ℕ → Prop
  | 0, i => Guarded w R 0 i
  | k+1, i => Guarded w R (k+1) i ∧
    ∀ j, parent w k j = i → j ∈ active w k → Enclosed w R k j

namespace Regular
variable (u : Regular w)
include u

theorem eventually_guarded (k i : ℕ) : ∀ᶠ R in atTop, Guarded w R k i := by
  obtain ⟨b,h,c⟩ := u.certified k (pt w i)
  exact (eventually_ge_atTop (2*b + dist (pt w i) 0)).mono fun _ l => ⟨b,h,c,l⟩

theorem eventually_enclosed (k i : ℕ) : ∀ᶠ R in atTop, Enclosed w R k i := by
  induction k generalizing i with
  | zero => exact u.eventually_guarded _ _
  | succ k ih =>
    have e : ∀ᶠ R in atTop, ∀ j ∈ {j | parent w k j = i}, Enclosed w R k j :=
      (eventually_all_finite (u.children k i)).mpr fun j _ => ih j
    filter_upwards [u.eventually_guarded (k+1) i,e] with R h a
    exact ⟨h,fun j f _ => a j f⟩

end Regular

end UniversalPoisson.Levels
