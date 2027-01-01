module

public import RadiusUpper
public import LocalLoss

@[expose] public section

/-! # Identifying the quantitative version with the common isomorphism -/
open Set Function Metric MeasureTheory Filter Bornology
open scoped NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Local
open Config Sites Clusters Levels Frames Codes UniversalPoisson.Tree UniversalPoisson.Tree.Forest

variable {d : ℕ} [NeZero d] {r b : ℝ≥0} {μ ν : Measure (Process d)}

variable {P : ℝ≥0 → Measure (Process d)} {F : Process d → Process d}

def Simultaneous (P : ℝ≥0 → Measure (Process d)) (b : ℝ≥0) (F : Process d → Process d) :=
  Measurable F ∧ ∃ G : Ioi (0 : ℝ≥0) × Process d → Process d, Measurable G ∧
    ∀ r : Ioi (0 : ℝ≥0), IsoAt (P r) (P b) F ∧ IsometricFactor (P r) F ∧
      Centered (P r) F ∧ (∀ᵐ x ∂P r, G (r,F x) = x) ∧
      (∀ᵐ y ∂P b, F (G (r,y)) = y) ∧ IsometricFactor (P b) (fun y => G (r,y))

theorem version (p : Laws P) (hb : 0 < b) [IsProbabilityMeasure (P b)]
    {t : CodeTable d} {Ψ : ProductMap d} {A : AbsMap d}
    (h : ∀ r, 0 < r → Plan (P r) (P b) t Ψ A) :
    Simultaneous P b (complete (p b hb) (h b hb).iso.mp.measurable) ∧
      ∀ r, 0 < r → complete (p b hb) (h b hb).iso.mp.measurable =ᵐ[P r] A ∘ Ψ := by
  have Q := p b hb
  have m := (h b hb).iso.mp.measurable
  let G := complete Q m
  have s : ∀ᵐ x ∂P b, x ∈ {x | Ready (P b) t x ((A ∘ Ψ) x)} := (h b hb).ready
  have ok (r : ℝ≥0) (hr : 0 < r) : G =ᵐ[P r] A ∘ Ψ ∧
      Finitary (window 0) (window 0) (P r) G :=
    complete_finitary Q m (p r hr) hb s ((h r hr).ready.mono fun _ e => e.sees Q)
  have u := complete_meas Q m
  have v (r : ℝ≥0) (hr : 0 < r) : IsoAt (P r) (P b) G :=
    (h r hr).iso.congr u (ok r hr).1.symm
  obtain ⟨J,l,e⟩ := joint_inverse_euclidean p u (fun r hr => (v r hr).inverse)
  refine ⟨⟨u,J,l,fun r => ?_⟩,fun r hr => (ok r hr).1⟩
  have a := v r r.property
  have j : IsometricFactor (P r) G := by
    apply equivariant (t := t) Q (p r r.property)
    filter_upwards [(h r r.property).ready,(ok r r.property).1] with x hx he
    rwa [he]
  have n : Measurable (fun y => J (r,y)) := l.comp measurable_prodMk_left
  exact ⟨a,j,centered (ok r r.property).2,e r,a.back_again n (e r),
    j.reverse (p r r.property) a n (e r)⟩

end UniversalPoisson.Local
