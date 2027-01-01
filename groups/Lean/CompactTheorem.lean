module

public import AdjustedPlan
public import CompactSplit
public import Subtuples

@[expose] public section

/-!
# Equivariant compact-space splitting from a single statistic

All Borel actions by measure-preserving automorphisms are allowed. A
compact group acting continuously on a compact metric probability space
with a diffuse statistic satisfies these hypotheses.
-/

open MeasureTheory Set Function IIDCloud EquivariantThinning.Cube
open FinitePoissonSplitting

noncomputable section
namespace PoissonGroups

variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] {ν : Measure S}
  [IsProbabilityMeasure ν] [NullSingletonClass ν] {G : Set (S ≃ᵐ S)}
  {m : ℕ} {a b : ℝ}

/-- The compact-space theorem with the scale and statistic of the paper.
The m-point statistic is the only code assumed. -/
theorem compact_theorem
    (hG : ∀ g ∈ G, MeasurePreserving g ν ν) {z : Tuple S m → ℝ}
    (mz : Measurable z) (sz : Invariant G z) (hd : DiffuseCode (fun _ : Fin m => ν) z)
    (hm : 2 ≤ m) (ho : b ≤ a) (hs : 3 * Real.sqrt a ≤ b)
    (hl : (m:ℝ) * (m+2) ≤ b) :
    ∃ F H, BlockSplit ν G a b m F H := by
  have h := adequate_of_sqrt hm ho hs hl
  exact compact_split ν hG (fun _ hn => ⟨Subtuples.extend (by omega) hn mz sz hd⟩)
    hm h.cpos h.dpos h.plan

end PoissonGroups
