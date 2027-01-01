module

public import StarLift
public import StarScale

@[expose] public section

/-!
# A randomized triple deletion for the star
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

lemma merged_light (b : 0 < T.b) (p : 0 < T.c) (c : 1/3 ≤ T.c) :
    (TwoCircles.model T.w (T.pos b p) T.total).Light := by
  intro i j e
  rw [TwoCircles.one] at e
  change T.w i + T.w j ≤ 2/3
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact T.total_le c
  · rw [add_comm]
    exact T.total_le c

theorem triple_rule (b : 0 < T.b) (c : 1/3 ≤ T.c) : F.TripleRule := by
  have p : 0 < T.c := by linarith only [c]
  have u := (TwoCircles.one _ _ _).matching.light_kernel (T.merged_light b p c)
  exact F.triple_iff.mpr ⟨_,F.lift_kernel u T.label3 T.sums
    (fun x y => (T.edge3 x y b p).mpr)⟩

end Star

end Family
end Tori
end EquivariantThinning
