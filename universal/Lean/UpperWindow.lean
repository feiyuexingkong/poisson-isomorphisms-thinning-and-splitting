module

public import CommonVersion

@[expose] public section

/-! # Upper bound, including a Borel coding radius and Borel prediction -/
open Set Function Metric MeasureTheory Filter Bornology
open scoped NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Local
open Config Sites Clusters Levels Frames Codes UniversalPoisson.Tree UniversalPoisson.Tree.Forest

variable {d : ℕ} [NeZero d] {r b : ℝ≥0} {μ ν : Measure (Process d)}

variable {P : ℝ≥0 → Measure (Process d)}

theorem upper_window (p : Laws P) (hb : 0 < b) :
    ∃ (F : Process d → Process d) (W : Process d → ℝ≥0∞),
      Simultaneous P b F ∧ Measurable W ∧ Sufficient F W ∧
      ∀ r, 0 < r → ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℝ in atTop,
        loss (P r) F R ≤ (P r).real {x | ENNReal.ofReal R < W x} ∧
        (P r).real {x | ENNReal.ofReal R < W x} ≤ C / R^d := by
  have Q := p b hb
  have := Q.prob
  obtain ⟨t,Ψ,A,h⟩ := plans p Q hb
  have m := (h b hb).iso.mp.measurable
  have f := (version p hb h).1
  have a := sufficient Q m
  refine ⟨_,_,f,radius_meas Q m,a,fun r hr => ?_⟩
  have := (p r hr).prob
  obtain ⟨C,l,z⟩ := (h r hr).upper (h b hb) (p r hr) hr Q hb
  exact ⟨C,l,z.mono fun _ e => ⟨a.loss_le f.1,e⟩⟩

end UniversalPoisson.Local
