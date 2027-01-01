module

public import Sharp
public import AbsRain

@[expose] public section

/-! # One version simultaneously realizes the isomorphism, the radius bounds and the rain -/
open Set Function Metric MeasureTheory Filter Bornology
open scoped NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Local
open Config Sites Clusters Levels Frames Codes UniversalPoisson.Tree UniversalPoisson.Tree.Forest

variable {d : ℕ} [NeZero d] {r b : ℝ≥0} {μ ν : Measure (Process d)}

variable {P : ℝ≥0 → Measure (Process d)}

/-- The same version also realizes the space-time coupling. All source rates are allowed.
The lower estimate remains valid for an arbitrary Borel modification at that rate. -/
theorem sharp_rain (p : Laws P) (hb : 0 < b) :
    ∃ (F : Process d → Process d) (W : Process d → ℝ≥0∞)
      (Ψ : ProductMap d) (A : AbsMap d) (Z : Process d → Shower d),
      Coupling P (P b) A Z ∧
      (∀ r, 0 < r → IsoAt (P r) ((P r).prod (P b)) Ψ ∧
        IsoAt ((P r).prod (P b)) (P b) A ∧ F =ᵐ[P r] A ∘ Ψ) ∧
      Simultaneous P b F ∧ Measurable W ∧ Sufficient F W ∧
      ∀ r, 0 < r → ∃ c C : ℝ, 0 < c ∧ c < C ∧
        (∀ᶠ R : ℝ in atTop, c / R^d ≤ loss (P r) F R ∧
          loss (P r) F R ≤ (P r).real {x | ENNReal.ofReal R < W x} ∧
          (P r).real {x | ENNReal.ofReal R < W x} ≤ C / R^d) ∧
        ∀ G : Process d → Process d, Measurable G → G =ᵐ[P r] F →
          ∃ c' : ℝ, 0 < c' ∧ ∀ᶠ R : ℝ in atTop, c' / R^d ≤ loss (P r) G R := by
  have Q := p b hb
  have := Q.prob
  obtain ⟨t,Ψ,A,Z,z',h⟩ := rain p Q hb
  have l := (h b hb).toPlan
  have m := l.iso.mp.measurable
  obtain ⟨f,e⟩ := version p hb (fun r hr => (h r hr).toPlan)
  have a := sufficient Q m
  refine ⟨_,_,Ψ,A,Z,z',fun r hr => ⟨(h r hr).first,(h r hr).second,e r hr⟩,
    f,radius_meas Q m,a,fun r hr => ?_⟩
  have H := h r hr
  have := (p r hr).prob
  obtain ⟨C,k,z⟩ := H.upper l (p r hr) hr Q hb
  obtain ⟨c,j,u⟩ := H.lower (p r hr) hr Q hb f.1 (e r hr)
  refine ⟨c,C+c,j,by linarith,?_,fun G mG he =>
    H.lower (p r hr) hr Q hb mG (he.trans (e r hr))⟩
  filter_upwards [z,u,eventually_gt_atTop (0:ℝ)] with R hz hu hR
  exact ⟨hu,a.loss_le f.1,hz.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))⟩

end UniversalPoisson.Local
