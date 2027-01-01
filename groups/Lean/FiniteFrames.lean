module

public import ProtectedFamily

@[expose] public section

/-!
# The finite frame hypothesis

The acting group is represented by its isometries. The frame map is
recorded through evaluation and inverse evaluation. It sends the
distinguished origin to an input point of the finite set. Only its
values on the given Borel family are used.
-/

open MeasureTheory MeasurableSpace Set Filter Function TopologicalSpace Metric Bornology
open UniversalPoisson UniversalPoisson.Config FinitePoissonSplitting
open scoped ENNReal NNReal

noncomputable section
namespace Homogeneous
open IIDCloud

variable {E : Type*} [MetricSpace E] [MeasurableSpace E] {η : Measure E}

structure Scene (η : Measure E) where
  o : E
  moves : Set (E ≃ᵢ E)
  inv : ∀ g ∈ moves, g.symm ∈ moves
  trans : ∀ x : E, ∃ g ∈ moves, g o = x
  preserve : ∀ g ∈ moves, MeasurePreserving g η η

structure FrameFamily (S : Scene η) where
  n : ℕ
  two : 2 ≤ n
  u : ℝ
  nonneg : 0 ≤ u
  family : Set (Config E)
  borel : MeasurableSet family
  finite : ∀ Q ∈ family, Q.pts.Finite
  size : ∀ Q ∈ family, Q.pts.ncard = n
  small : ∀ Q ∈ family, ∀ x ∈ Q.pts, ∀ y ∈ Q.pts, dist x y ≤ u
  frame : Config E → E ≃ᵢ E
  forward : Measurable (fun p : Config E × E => frame p.1 p.2)
  reverse : Measurable (fun p : Config E × E => (frame p.1).symm p.2)
  acts : ∀ Q ∈ family, frame Q ∈ S.moves
  origin : ∀ Q ∈ family, frame Q S.o ∈ Q.pts
  equiv : ∀ g ∈ S.moves, ∀ Q ∈ family,
    carry g Q ∈ family ∧ ∀ y, frame (carry g Q) y = g (frame Q y)
  positive : ∃ d : ℝ, 0 < d ∧ (Measure.pi (fun _ : Fin n => η))
    {x | (∀ i, x i ∈ closedBall S.o d) ∧ ofCloud (sample x) ∈ family} ≠ 0

variable {S : Scene η} {F : FrameFamily S} {r : ℝ}

/-- Place an additional point in a far annulus, and the protected ball
farther away. Both distances are fixed before looking at the input. -/
structure Layout (F : FrameFamily S) (r : ℝ) where
  hr : 0 < r
  L : ℝ
  R : ℝ
  w : E
  wide : F.u + 2*r + 1 < L
  larger : L < R
  remote : 2*R + r < dist S.o w

namespace Layout

variable (p : Layout F r)

def b := dist S.o p.w + r + p.R
def span := 2*p.b + p.R

lemma positiveL : 1 < p.L := by linarith [F.nonneg,p.wide,p.hr]
lemma positiveR : 1 < p.R := p.positiveL.trans p.larger
lemma u_lt_L : F.u < p.L := by linarith [p.hr,p.wide]
lemma u_lt_R : F.u < p.R := p.u_lt_L.trans p.larger
lemma diameter : 2*r < p.L := by linarith [p.wide,F.nonneg]
lemma b_large : p.R < p.b := by unfold b; linarith [show 0 ≤ dist S.o p.w from dist_nonneg,p.hr]
lemma b_pos : 0 < p.b := by linarith [p.positiveR,p.b_large]
lemma span_pos : 0 < p.span := by unfold span; linarith [p.positiveR,p.b_pos]

def near (X : Config E) (q : E) := cut (closedBall q F.u) X

def witness (X : Config E) (q z : E) :=
  z ∈ X.pts ∧ p.L < dist z q ∧ dist z q ≤ p.R

def chart (X : Config E) (q : E) := F.frame (near (F := F) X q)

def raw (X : Config E) (q : E) :=
  near (F := F) X q ∈ F.family ∧ chart (F := F) X q S.o = q ∧ ∃! z, p.witness X q z

def separated (X : Config E) (q : E) :=
  p.raw X q ∧ ∀ y ∈ X.pts, p.raw X y → dist y q ≤ 2*p.b → y = q

def center (X : Config E) (q : E) := chart (F := F) X q p.w

def hole (X : Config E) (q : E) := closedBall (p.center X q) r

def guard (X : Config E) (q : E) := closedBall (p.center X q) (r+p.R)

def selected (X : Config E) (q : E) :=
  p.separated X q ∧ ∀ z ∈ X.pts, z ∈ p.guard X q → z ∈ p.hole X q

lemma raw_point {X : Config E} {q : E} (h : p.raw X q) : q ∈ X.pts := by
  rw [← h.2.1]
  exact (F.origin _ h.1).1

lemma chart_origin {X : Config E} {q : E} (h : p.selected X q) :
    chart (F := F) X q S.o = q := h.1.1.2.1

lemma point {X : Config E} {q : E} (h : p.selected X q) : q ∈ X.pts := p.raw_point h.1.1

def sites (X : Config E) := cut {q | p.selected X q} X

lemma is_site (X : Config E) (q : E) : q ∈ (p.sites X).pts ↔ p.selected X q :=
  ⟨fun h => h.2,fun h => ⟨p.point h,h⟩⟩

end Layout
end Homogeneous
