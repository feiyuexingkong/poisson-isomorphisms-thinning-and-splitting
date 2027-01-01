module

public import NodeSymmetry
public import FiniteCompletion

@[expose] public section

/-! # Pairwise distinct heights, and certificates for unmarked sites -/
open Set Function Metric MeasureTheory Filter Bornology
open scoped NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Levels
open Config Sites Clusters

variable {d : ℕ} {r : ℝ≥0} {μ : Measure (Process d)}

open Tree.Forest Codes

theorem almost_injective : ∀ᵐ u ∂seeds ℕ, Injective u := by
  have v (i j : ℕ) : ∀ᵐ u ∂seeds ℕ, u i = u j → i = j := by
    by_cases h : i = j
    · exact Eventually.of_forall fun _ _ => h
    let f : Fin 2 → ℕ := ![i,j]
    have hf : Injective f := by
      intro a b
      fin_cases a <;> fin_cases b <;> simp [f,h,Ne.symm h]
    have p := project unitLaw hf
    filter_upwards [p.quasiMeasurePreserving.ae (IIDCloud.ae_injective unitLaw 2)] with u hu e
    have cl : (0 : Fin 2) = 1 := hu e
    exact (zero_ne_one cl).elim
  exact (ae_all_iff.mpr (fun i => ae_all_iff.mpr (v i))).mono fun _ h _ _ => h _ _

variable [NeZero d]

def Rich (x : Process d) : Prop :=
  x ∈ (realized d).plentiful ∧ ∀ c : Space d, ∃ b, 0 < b ∧ Certified
    ((realized d).active x).pts c b

theorem rich (P : Poisson volume r μ) (hr : 0 < r) : ∀ᵐ x ∂μ, Rich x := by
  have a := Measure.ae_ae_of_ae_prod (regular P hr)
  filter_upwards [ae_of_ae_map (realized d).describe_meas.aemeasurable a] with x hx
  obtain ⟨u,g⟩ := hx.exists
  refine ⟨g.many,fun c => ?_⟩
  obtain ⟨b,h,t⟩ := g.certified 0 c
  refine ⟨b,h,fun y e => ?_⟩
  obtain ⟨_,⟨i,_,rfl⟩,l⟩ := t y e
  exact ⟨_,g.points i,l⟩

end UniversalPoisson.Levels
