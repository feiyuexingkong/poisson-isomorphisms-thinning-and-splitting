module

public import SeedRanks
public import HiddenPercentile

@[expose] public section

/-!
# A common routing rule for both colors

Large blocks supply visible frames, including large blocks with only
one color. Every active block supplies a tag and an independent array.
The least tag chooses the array. An independent choice by frame label
orders the positions. Small hidden samples use the first available
frame for their own uniformly distributed tag and array.
-/

open MeasureTheory Set Filter Function IIDCloud EquivariantThinning.Cube
open UniversalPoisson.Codes FinitePoissonSplitting
open scoped ENNReal

noncomputable section
namespace PoissonGroups
namespace Binary

abbrev OptFrame (S : Type*) (m : ℕ) := Unit ⊕ Tuple S m

structure Frames (I S : Type*) [MeasurableSpace S] (m : ℕ) where
  label : OptFrame S m → ℝ
  key : I → OptFrame S m → I → S → ℝ
  label_meas : Measurable label
  key_meas : ∀ i j, Measurable (fun p : OptFrame S m × S => key i p.1 j p.2)

variable {I S : Type*} {m : ℕ} [MeasurableSpace S]

def large (v : Sight S m) := m < v.2.1
def ready (v : Views I S m) := fun i => large (v i)
def donor (v : Views I S m) := fun i => active (v i)

structure Favorable (K : Frames I S m) (v : Views I S m) : Prop where
  valid : ∀ i, ready v i → Injective (uncurry (K.key i (v i).2.2))
  apart : ∀ i j, ready v i → ready v j → K.label (v i).2.2 = K.label (v j).2.2 → i = j
  frames : ∃ i, ready v i
  supply : ∃ i, donor v i
  pair : ∀ i j, targets v i ≠ ∅ → donor v j → ready v i ∨ ready v j

namespace Nest

variable (N : Nest I) (K : Frames I S m)

def level (p : I → Prop) (i : I) := seek fun k => ∃ j ∈ N.cell i k, p j

def frame (v : Views I S m) (i : I) (k : ℕ) :=
  winner i (N.cell i k) (ready v) (fun j => K.label (v j).2.2)

def coordinates (v : Views I S m) (i : I) := K.key i (v i).2.2

def reference (v : Views I S m) (i : I) :=
  N.frame K v i (N.level (ready v) i)

def route : Route I S m := fun p i x =>
  let k := N.level (donor p.1) i
  let C := N.cell i k
  let j := winner i C (donor p.1) p.2
  let u := coordinates K p.1 (N.frame K p.1 i k)
  (j,k,rank C (targets p.1) u (u i x))

variable [StandardBorelSpace S] (ν : Measure S) [IsProbabilityMeasure ν] [NullSingletonClass ν]

def source : Source I S m := fun v i t =>
  if m < (v i).2.1 then t.1 else
    percentile ν (v i).2.1 (coordinates K v (N.reference K v i) i) t.2

end Nest

end Binary
end PoissonGroups
