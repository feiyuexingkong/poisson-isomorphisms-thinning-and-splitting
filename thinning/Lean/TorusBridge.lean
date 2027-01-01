module

public import FiniteTripleTest
public import TwoCircles
public import FiveTori

@[expose] public section

/-!
# Theorem 6.1 from the coordinate sets and the probability vector
-/
open MeasureTheory Set Filter IIDCloud
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Tori
open TV Counts

namespace Coordinates

variable {I D : Type*} [Fintype I] [Fintype D]
variable [MeasurableSpace I] [MeasurableSingletonClass I]
variable (J : I → Finset D) (nonempty : ∀ i, (J i).Nonempty)
variable (w : I → ℝ) (pos : ∀ i, 0 < w i) (total : ∑ i, w i = 1)

/-- The four conditions of Theorem 6.1. The sole combinatorial hypothesis
is that each coordinate set is disjoint from at most one other. -/
theorem bridge
    (m : ∀ i j k, Disjoint (J i) (J j) → Disjoint (J i) (J k) → j = k) :
    let F := family J nonempty w pos total
    (Universal F.law (action J) ↔ F.AllCounts) ∧
    (F.AllCounts ↔ ExactPair F.law (action J) 1) ∧
    (ExactPair F.law (action J) 1 ↔
      ∃ h, F.Endpoint h ∧ ∀ B, F.weight B ^ 2 + 2 * F.cross h B ≤ F.weight B) :=
  (arcs J nonempty w pos total).bridge fun i j k a b =>
    m i j k ((edge_iff_disjoint J _ _).mp a) ((edge_iff_disjoint J _ _).mp b)

theorem counts_iff
    (m : ∀ i j k, Disjoint (J i) (J j) → Disjoint (J i) (J k) → j = k)
    (b : (family J nonempty w pos total).FullTest)
    {p q : Counts.Seq} (hp : Law p) (hq : Law q) :
    Feasible (family J nonempty w pos total).law (action J) p q ↔ Criterion p q 0 := by
  let F := family J nonempty w pos total
  obtain ⟨_,u,v⟩ := bridge J nonempty w pos total m
  refine ⟨fun ⟨_,s,e⟩ => ?_,u.mpr (v.mpr b) p q hp hq⟩
  have t : Criterion p q (tau F.law F.G) := thinning_necessary hp hq s e
  rwa [F.tau_zero] at t

end Coordinates
namespace TwoCircles

variable (w : Fin 3 → ℝ) (p : ∀ i, 0 < w i) (s : ∑ i, w i = 1)

theorem universal_threshold :
    Universal (model w p s).law (Coordinates.action J) ↔ max (w 0) (w 1) ≤ w 2 := by
  obtain ⟨a,b,_⟩ := (Coordinates.arcs J nonempty w p s).bridge (one w p s).matching
  exact a.trans (b.trans (threshold w p s))

end TwoCircles
end Tori
end EquivariantThinning
