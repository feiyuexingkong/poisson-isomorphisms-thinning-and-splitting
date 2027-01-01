module

public import SourceCost

@[expose] public section

/-! # Both stages with a shared choice of forward maps -/
open Set Function Metric MeasureTheory Filter Bornology
open scoped NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Local
open Config Sites Clusters Levels Frames Codes UniversalPoisson.Tree UniversalPoisson.Tree.Forest

variable {d : ℕ} [NeZero d] {r b : ℝ≥0} {μ ν : Measure (Process d)}

abbrev ProductMap (d : ℕ) := Process d → Process d × Process d
abbrev AbsMap (d : ℕ) := Process d × Process d → Process d

variable [IsProbabilityMeasure ν]
structure Plan (μ ν : Measure (Process d)) [IsProbabilityMeasure ν]
    (t : CodeTable d) (Ψ : ProductMap d) (A : AbsMap d) : Prop where
  first : IsoAt μ (μ.prod ν) Ψ
  second : IsoAt (μ.prod ν) ν A
  shows : ∀ᵐ x ∂μ, ProductStep ν x (Ψ x).1 (Ψ x).2
  stores : ∀ᵐ p ∂μ.prod ν, AbsStep t p.1 p.2 (A p)

theorem plans {P : ℝ≥0 → Measure (Process d)} (p : Laws P)
    (Q : Poisson volume b ν) (hb : 0 < b) :
    ∃ (t : CodeTable d) (Ψ : ProductMap d) (A : AbsMap d),
      ∀ r, 0 < r → Plan (P r) ν t Ψ A := by
  obtain ⟨Ψ,_,h⟩ := with_packet p Q
  obtain ⟨t,A,_,v⟩ := with_abs p Q hb
  exact ⟨t,Ψ,A,fun r hr => ⟨(h r hr).1,(v r hr).1,(h r hr).2,(v r hr).2⟩⟩

namespace Plan
variable {t : CodeTable d} {Ψ : ProductMap d} {A : AbsMap d} (p : Plan μ ν t Ψ A)
include p

theorem iso : IsoAt μ ν (A ∘ Ψ) := p.second.comp p.first

theorem ready : ∀ᵐ x ∂μ, Ready ν t x ((A ∘ Ψ) x) := by
  filter_upwards [p.shows,p.first.mp.quasiMeasurePreserving.ae p.stores] with x a l
  exact ⟨_,_,a,l⟩

end Plan

end UniversalPoisson.Local
