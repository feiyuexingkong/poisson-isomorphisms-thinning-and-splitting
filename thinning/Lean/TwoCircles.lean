module

public import SingleEdge
public import TorusPair
public import RigidAtom

@[expose] public section

/-!
# Two independently rotating circles and their product torus
-/
open MeasureTheory Set Filter
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Tori.TwoCircles
open TV Coordinates

def J (i : Fin 3) : Finset (Fin 2) :=
  if i = 0 then {0} else if i = 1 then {1} else {0,1}

lemma nonempty : ∀ i, (J i).Nonempty := by decide

def model (w : Fin 3 → ℝ) (p : ∀ i, 0 < w i) (s : ∑ i, w i = 1) :=
  family J nonempty w p s

variable (w : Fin 3 → ℝ) (p : ∀ i, 0 < w i) (s : ∑ i, w i = 1)

lemma one : (model w p s).OneEdge 0 1 := by
  change ∀ x y, edge J x y ↔ _
  simp only [edge_iff_disjoint]
  decide

theorem threshold :
    ExactPair (model w p s).law (action J) 1 ↔ max (w 0) (w 1) ≤ w 2 := by
  have z : 1 - w 0 - w 1 = w 2 := by
    have t := s
    simp [Fin.sum_univ_succ] at t
    linarith only [t]
  exact ((model w p s).full_test_iff.trans (one w p s).full_test).trans
    (show max (w 0) (w 1) ≤ 1 - w 0 - w 1 ↔ _ by rw [z])

theorem equal_circles (e : w 0 = w 1) :
    ExactPair (model w p s).law (action J) 1 ↔ 1/3 ≤ w 2 := by
  rw [threshold,e,max_self]
  have t := s
  simp [Fin.sum_univ_succ,e] at t
  constructor <;> intro a <;> linarith only [t,a]

theorem invariant_atom (z : X J × X J → ℝ)
    (h : ∀ g ∈ action J, ∀ x y, z (g x,g y) = z (x,y)) :
    ∃ t, w 0 * w 1 ≤ ((model w p s).law.prod (model w p s).law).real {q | z q = t} :=
  (model w p s).rigid_atom (one w p s).edge z h

end Tori.TwoCircles
end EquivariantThinning
