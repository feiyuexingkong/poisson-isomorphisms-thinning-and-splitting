module

public import MatchView

@[expose] public section

/-! # Local agreement on the whole strict cell -/
open Set Function Metric MeasureTheory Filter Bornology
open scoped NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Local
open Config Sites Clusters Levels Frames Codes UniversalPoisson.Tree UniversalPoisson.Tree.Forest

variable {d : ℕ} [NeZero d] {r b : ℝ≥0} {μ ν : Measure (Process d)}

open Voronoi

variable {g : Space d ≃ᵢ Space d} {x x' y y' a a' : Process d} {c z : Space d}
  {B R : ℝ}

variable [IsProbabilityMeasure ν]
variable (Q : Poisson volume b ν) (p : ProductStep ν x a y) (q : ProductStep ν x' a' y')
include Q p q

theorem ProductStep.atCenter (m : Match g R x x') (hc : c ∈ (centers x).pts)
    (l : 2*B + dist c 0 + 48 ≤ R) (hb : 0 < B) (t : Certified (centers x).pts c B) :
    mark a' (g c) = mark a c ∧ g ⁻¹' cell (centers x') (g c) = cell (centers x) c ∧
    ∀ z ∈ cell (centers x) c, z ∈ y.pts ↔ g z ∈ y'.pts := by
  have s : Match g (R-48) (centers x) (centers x') := m.sites (by linarith)
  have f := s.sameCell hb t (by linarith)
  have k : 47 + dist c 0 ≤ R := by linarith
  have j := q.local_read (g c) ((s c (by linarith)).mp hc)
  rw [(m.frame hc k).2,m.transport Q hc k f,p.local_read c hc] at j
  have l := congrArg Prod.fst j
  refine ⟨(congrArg Prod.snd j).symm,f,?_⟩
  have h : view (desk x' (g c)) (carry g y) = view (desk x' (g c)) y' :=
    (m.viewing hc k f y).trans l
  have e := ((observation d).sees (desk x' (g c)) _ _).mp h
  intro z hz
  exact (carry_mem g y z).symm.trans (eq_on e (show z ∈ g ⁻¹' cell (centers x') (g c)
    by rw [f]; exact hz))

end UniversalPoisson.Local
