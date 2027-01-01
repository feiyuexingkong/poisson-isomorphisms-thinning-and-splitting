module

public import StarMiddle

@[expose] public section

/-!
# Scaling a full star solution to every rate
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

namespace Star

variable {F} (T : F.Star)

theorem all_pairs [StandardBorelSpace S] (c : 1/3 ≤ T.c) (b : 0 < T.b) (p : T.Partition) :
    F.AllPairs := by
  intro t l h
  rcases le_total t (2/3) with u|u
  · exact (T.low_scale c l u).profile
  rcases le_total t (2*T.a) with e|e
  · exact (T.middle_scale c p u e h).profile
  · exact (T.high_scale c b p u e h).profile

end Star

end Family
end Tori
end EquivariantThinning
