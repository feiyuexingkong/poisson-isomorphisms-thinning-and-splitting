module

public import PalmBridge
public import SegmentCoordinates
public import CodeBorel

@[expose] public section

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry.Palm


namespace Line

open RenewalSymmetry.Segment (Piece stitch offset duration reflected)

variable {A : Type*}

/-- Every boundary in the concatenated sample is one of the segment
endpoints, and conversely. -/
def ExactCuts (E : Set (Series A)) (y : Series (Piece A)) : Prop :=
  ∀ j : ℤ, roll j (stitch y) ∈ E ↔ j ∈ Set.range (offset y)

def FiniteTest (E : Set (Series A)) (d : ℕ) : Prop :=
  ∀ x y : Series A, (∀ i ∈ Icc (-(d:ℤ)) d, x i = y i) → (x ∈ E ↔ y ∈ E)

variable [MeasurableSpace A]

/-- Input to the stationary segmentation theorem. No spatial encoding,
choice of origin or finitary conclusion is assumed. -/
structure Parsing (F : Measure A) (P : Measure (Piece A)) (E : Set (Series A))
    (τ : A → A) : Prop where
  event : MeasurableSet E
  positive : iid F E ≠ 0
  finite : ∃ d : ℕ, FiniteTest E d
  reverse : ∀ x, rev τ x ∈ E ↔ x ∈ E
  concatenate : MeasurePreserving stitch (iid P) (pointed F E)
  cuts : ∀ᵐ y ∂iid P, ExactCuts E y

end Line
end RenewalSymmetry.Palm
