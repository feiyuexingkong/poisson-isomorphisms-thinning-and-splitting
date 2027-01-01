module

public import RadiusPlan

@[expose] public section

/-! # The inverse product step reads the local mark -/
open Set Function Metric MeasureTheory Filter Bornology
open scoped NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Local
open Config Sites Clusters Levels Frames Codes UniversalPoisson.Tree UniversalPoisson.Tree.Forest

variable {d : ℕ} [NeZero d] {r b : ℝ≥0} {μ ν : Measure (Process d)}

open Voronoi
variable [IsProbabilityMeasure ν] {x x' a a' y : Process d} {c : Space d} {R : ℝ}

theorem ProductStep.letter (p : ProductStep ν x a y) (m : c ∈ (centers a).pts) :
    mark x c = Codes.put ν (observation d).measurable (desk a c) (y,mark a c) := by
  let i := position 0 (centers a) c
  have n : numbered 0 (centers a) i = c := numbered_of_mem 0 m
  have n' : numbered 0 (centers x) i = c := by rw [← p.equal,n]
  have e : (read x).2 i = Codes.put ν (observation d).measurable (atSite (data a) i)
      (y,(read a).2 i) := congrArg (fun v : State d => v.2 i) p.formula
  have f : atSite (data a) i = desk a c := by
    change (centers a,numbered 0 (centers a) i,attached (core a,numbered 0 (centers a) i)) = _
    rw [n]
    rfl
  rwa [f,read_mark,n',read_mark,n] at e

omit [NeZero d] in
theorem put_eq {s t : Descriptor d} (h : ∀ y, view s y = view t y) (y : Process d) (u : ℝ) :
    Codes.put ν (observation d).measurable s (y,u) =
      Codes.put ν (observation d).measurable t (y,u) := by
  have a : shape ν (observation d).measurable s = shape ν (observation d).measurable t :=
    Subtype.ext (congrArg (fun f => ν.map f) (funext h))
  unfold Codes.put
  rw [a]
  exact congrArg (fun z => (packed _).encode _ (z,u)) (h y)

end UniversalPoisson.Local
