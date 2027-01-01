module

public import LocalPacking

@[expose] public section

/-! # Relating the global product map to individual site observations -/
open Set Function Metric MeasureTheory Filter Bornology
open scoped NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Local
open Config Sites Clusters Levels Frames Codes UniversalPoisson.Tree UniversalPoisson.Tree.Forest

variable {d : ℕ} [NeZero d] {r b : ℝ≥0} {μ ν : Measure (Process d)}

open Voronoi

variable [IsProbabilityMeasure ν]

def desk (x : Process d) (c : Space d) : Descriptor d :=
  (centers x,c,attached (core x,c))

structure ProductStep (ν : Measure (Process d)) [IsProbabilityMeasure ν]
    (x a y : Process d) : Prop extends Rewrite x a where
  ample : Rich x
  covers : ∀ z ∈ y.pts, ∃ c ∈ (centers x).pts, z ∈ cell (centers x) c
  local_read : ∀ c ∈ (centers x).pts, unveil ν (desk x c) (mark x c) =
    (view (desk x c) y,mark a c)
  formula : read x = pack ν (data a,y,(read a).2)

def projectMax (v : Mixed d) := (v.1,v.2.2)

omit [NeZero d] in
theorem public_projection (baseLaw : Measure (Data (Space d))) [IsProbabilityMeasure baseLaw] :
    MeasurePreserving projectMax (baseLaw.prod (ν.prod (seeds ℕ))) (baseLaw.prod (seeds ℕ)) :=
  (MeasurePreserving.id baseLaw).prod measurePreserving_snd

theorem packet {x a : Process d} {v : Mixed d}
    (p : Rich x) (r : a ∈ (euclideanSlots d).valid)
    (h : read x = pack ν v) (f : read a = projectMax v)
    (b : allocated v) (u : unsealed ν v) : ProductStep ν x a v.2.1 := by
  have ex : data x = v.1 := congrArg Prod.fst h
  have ea : data a = v.1 := congrArg Prod.fst f
  have sx : centers x = v.1.1 := congrArg Prod.fst ex
  have sa : centers a = v.1.1 := congrArg Prod.fst ea
  have whole : read x = pack ν (data a,v.2.1,(read a).2) := by
    rw [f,ea]
    exact h
  refine ⟨⟨ea.trans ex.symm,r⟩,p,?_,?_,whole⟩
  · intro z hz
    obtain ⟨i,hi⟩ := b z hz
    have m := (numbered_good 0 (x := centers x) p.1 i).1
    rw [sx] at m ⊢
    exact ⟨_,m,hi⟩
  intro c hc
  let i := position 0 (centers x) c
  have ei : numbered 0 (centers x) i = c := numbered_of_mem 0 hc
  have ev : numbered 0 v.1.1 i = c := by rwa [← sx]
  have ai : numbered 0 (centers a) i = c := by rw [sa,ev]
  have em : (pack ν v).2 i = mark x c := by rw [← h,read_mark,ei]
  have eu : v.2.2 i = mark a c := by
    change (projectMax v).2 i = _
    rw [← f,read_mark,ai]
  have et : atSite v.1 i = desk x c := by
    have sk : core x = v.1.2.1 := congrArg (fun p => p.2.1) ex
    rw [atSite,desk,ev,sk,sx]
  have z := u i
  rwa [em,eu,et] at z

end UniversalPoisson.Local
