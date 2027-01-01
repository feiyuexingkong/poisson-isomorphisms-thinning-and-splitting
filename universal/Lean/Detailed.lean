module

public import ReverseCost
public import UpperWindow

@[expose] public section

/-! # A common version with explicit readback for every record -/
open Set Function Metric MeasureTheory Filter Bornology
open scoped NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Local
open Config Sites Clusters Levels Frames Codes UniversalPoisson.Tree UniversalPoisson.Tree.Forest

variable {d : ℕ} [NeZero d] {r b : ℝ≥0} {μ ν : Measure (Process d)}

variable [IsProbabilityMeasure ν]
structure Detailed (μ ν : Measure (Process d)) [IsProbabilityMeasure ν]
    (t : CodeTable d) (Ψ : ProductMap d) (A : AbsMap d) : Prop extends Plan μ ν t Ψ A where
  records : ∀ᵐ p ∂μ.prod ν, Recorded t p.1 p.2 (A p)

theorem detailed {P : ℝ≥0 → Measure (Process d)} (p : Laws P)
    (Q : Poisson volume b ν) (hb : 0 < b) :
    ∃ (t : CodeTable d) (Ψ : ProductMap d) (A : AbsMap d),
      ∀ r, 0 < r → Detailed (P r) ν t Ψ A := by
  obtain ⟨Ψ,_,h⟩ := with_packet p Q
  obtain ⟨t,A,_,v⟩ := with_record p Q hb
  refine ⟨t,Ψ,A,fun r hr => ?_⟩
  exact ⟨⟨(h r hr).1,(v r hr).1,(h r hr).2,(v r hr).2.mono
    fun _ l => l.toAbsStep⟩,(v r hr).2⟩

end UniversalPoisson.Local
