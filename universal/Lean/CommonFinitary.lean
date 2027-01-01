module

public import MotionLaw

@[expose] public section

/-! # A common finitary Poisson isomorphism in every positive dimension -/
open Set Function Metric MeasureTheory Filter Bornology
open scoped NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Local
open Config Sites Clusters Levels Frames Codes UniversalPoisson.Tree UniversalPoisson.Tree.Forest

variable {d : ℕ} [NeZero d] {r b : ℝ≥0} {μ ν : Measure (Process d)}

variable {P : ℝ≥0 → Measure (Process d)} {F : Process d → Process d}

theorem equivariant [IsProbabilityMeasure ν] {t : CodeTable d}
    (Q : Poisson volume b ν) (A : Poisson volume r μ)
    (h : ∀ᵐ x ∂μ, Ready ν t x (F x)) : IsometricFactor μ F := by
  intro g
  filter_upwards [h,(invariant A g).quasiMeasurePreserving.ae h] with x a l
  exact a.carry_eq Q g l

/-- A common version with pointwise window guarantees even on exceptional completions. -/
theorem forward (p : Laws P) (hb : 0 < b) :
    ∃ F : Process d → Process d, Measurable F ∧
      ∀ r, 0 < r → IsoAt (P r) (P b) F ∧ IsometricFactor (P r) F ∧
        Finitary (window 0) (window 0) (P r) F := by
  have Q := p b hb
  have := Q.prob
  obtain ⟨t,U,m,h⟩ := assembled p Q hb
  let S := {x | Ready (P b) t x (U x)}
  have s : ∀ᵐ x ∂P b, x ∈ S := (h b hb).2
  refine ⟨complete Q m,complete_meas Q m,fun r hr => ?_⟩
  obtain ⟨j,a⟩ := h r hr
  obtain ⟨e,f⟩ := complete_finitary Q m (p r hr) hb s
    (a.mono fun _ hx => hx.sees Q)
  refine ⟨j.congr (complete_meas Q m) e.symm,equivariant (t := t) Q (p r hr) ?_,f⟩
  filter_upwards [a,e] with x hx he
  rwa [he]

/-- Theorem 1.1. The same forward map for every source, and a jointly Borel
inverse. Equivariance is asserted for each Euclidean isometry, in both directions. -/
theorem common_finitary (p : Laws P) (hb : 0 < b) :
    ∃ (F : Process d → Process d) (G : Ioi (0 : ℝ≥0) × Process d → Process d),
      Measurable F ∧ Measurable G ∧ ∀ r : Ioi (0 : ℝ≥0),
        IsoAt (P r) (P b) F ∧ IsometricFactor (P r) F ∧ Centered (P r) F ∧
        Finitary (window 0) (window 0) (P r) F ∧
        (∀ᵐ x ∂P r, G (r,F x) = x) ∧ (∀ᵐ y ∂P b, F (G (r,y)) = y) ∧
        IsometricFactor (P b) (fun y => G (r,y)) := by
  obtain ⟨F,m,h⟩ := forward p hb
  obtain ⟨G,l,e⟩ := joint_inverse_euclidean p m (fun r hr => (h r hr).1.inverse)
  refine ⟨F,G,m,l,fun r => ?_⟩
  obtain ⟨j,a,f⟩ := h r r.property
  have mg : Measurable (fun y => G (r,y)) := l.comp measurable_prodMk_left
  exact ⟨j,a,centered f,f,e r,j.back_again mg (e r),a.reverse (p r r.property) j mg (e r)⟩

end UniversalPoisson.Local
