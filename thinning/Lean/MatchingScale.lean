module

public import LowScale
public import HighScale

@[expose] public section

/-!
# Scale lemma for the matching graph
-/
open MeasureTheory Set Filter
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Tori
namespace Family
open Flow TV

variable {I S : Type*} [Fintype I] [MeasurableSpace S]
variable (F : Family I S)

/-- Every rate is attained. Empty decisions are used on the rigid rows
below 1 - β. Above that threshold we orient every edge, choosing
the heavy endpoint if one exists. -/
theorem scale [StandardBorelSpace S] (m : F.Matching) (a : F.FullTest)
    (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) : ExactPair F.law F.G t := by
  rcases le_total t (1 - F.beta) with h|h
  · exact m.low_scale a lo h
  · exact m.high_scale a h hi

end Family
end Tori
end EquivariantThinning
