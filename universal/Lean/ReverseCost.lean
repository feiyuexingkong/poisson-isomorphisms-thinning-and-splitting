module

public import ReverseLetter

@[expose] public section

/-! # The two first inputs agree if only remote counts are changed -/
open Set Function Metric MeasureTheory Filter Bornology
open scoped NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Local
open Config Sites Clusters Levels Frames Codes UniversalPoisson.Tree UniversalPoisson.Tree.Forest

variable {d : ℕ} [NeZero d] {r b : ℝ≥0} {μ ν : Measure (Process d)}

open Voronoi
variable [IsProbabilityMeasure ν] {x x' a a' y : Process d} {c : Space d} {R : ℝ}

theorem ProductStep.reverse (p : ProductStep ν x a y) (q : ProductStep ν x' a' y)
    (vx : x ∈ (euclideanSlots d).valid) (vx' : x' ∈ (euclideanSlots d).valid)
    (l : 100 ≤ R) (u : read a ∉ failedSource d (R/8))
    (m : Match (IsometryEquiv.refl _) (2*R) a a') : Match (IsometryEquiv.refl _) R x x' := by
  have pa : Rewrite a x := ⟨p.same.symm,vx⟩
  have qa : Rewrite a' x' := ⟨q.same.symm,vx'⟩
  have s : Match (IsometryEquiv.refl _) (2*R-48) (centers a) (centers a') :=
    m.sites (by linarith)
  apply pa.matched qa (m.shrink (by linarith))
  intro c hc h
  have i : c ∈ (centers a').pts := (s c (by linarith)).mp hc
  have e : cut (ball c 47) a = cut (ball c 47) a' := eq_cut fun z hz =>
    m z (by linarith [mem_ball.mp hz,dist_triangle z c 0])
  have f := (local_frame hc e).1
  have b : Rich a := by
    have g := p.ample
    change (centers a).pts.Infinite ∧ ∀ v, ∃ r, 0 < r ∧ Certified (centers a).pts v r
    rw [p.equal]
    exact g
  have t : Certified (centers a).pts c (2*(R/8)) :=
    fun z hz => sourceTest b u z (by linarith [dist_triangle z c 0])
  have j := local_cell (x := centers a) (y := centers a') (by linarith) t
    (fun z hz => s z (by linarith [dist_triangle z c 0]))
  have k : ∀ v, view (desk a' c) v = view (desk a c) v := by
    intro v
    simp only [view,desk,Voronoi.region,f,j]
  change mark x' c = mark x c
  rw [p.letter hc,q.letter i,show mark a' c = mark a c from (m.frame hc (by linarith)).2]
  exact put_eq k _ _

end UniversalPoisson.Local
