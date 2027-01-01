module

public import RainChain

@[expose] public section

/-! # Projective identification and the coupling criterion -/
open MeasureTheory Function Set Filter ProbabilityTheory Bornology
open scoped Classical NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Rain
open Config UniversalPoisson.Tree UniversalPoisson.Tree.Forest

variable {E : Type*} [MetricSpace E] [MeasurableSpace E]
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

variable {D : Rate → Ω → Config E}

def path (D : Rate → Ω → Config E) (x : Ω) : History E := fun i => D i x

theorem path_meas (m : ∀ i, Measurable (D i)) : Measurable (path D) := Measurable.of_eval m

theorem restrict_past (m : ∀ i, Measurable (D i)) (S : Finset Rate) :
    (μ.map (path D)).map (S.restrict (π := fun _ => Config E)) =
      (μ.map (past D S)).map (S.restrict (π := fun _ => Config E)) := by
  have a : Measurable (S.restrict (π := fun _ => Config E)) :=
    Measurable.of_eval fun i => measurable_pi_apply i.val
  rw [Measure.map_map a (path_meas m),Measure.map_map a (past_meas m S)]
  congr 1
  funext x i
  exact (ite_eq_left i.property).symm

theorem Chain.unique {P : ℝ≥0 → Measure (Config E)}
    {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'} {C : Rate → Ω' → Config E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : Chain P μ D) (g : Chain P ν C) :
    μ.map (path D) = ν.map (path C) := by
  let L := fun S : Finset Rate => (μ.map (path D)).map (S.restrict (π := fun _ => Config E))
  have q : IsProjectiveLimit (α := fun _ : Rate => Config E) (μ.map (path D)) L := fun _ => rfl
  refine q.unique ?_
  intro S
  unfold L
  rw [restrict_past (fun i => (g.single i).measurable),restrict_past (fun i => (f.single i).measurable),
    f.finite g S]

theorem via_extension {Ω' : Type*} [MeasurableSpace Ω'] {M : Measure Ω'}
    {ν : Measure (Config E)} {S : Finset Rate} {r b : Rate}
    {U W : Ω' → Ω} {Y : Ω' → Config E}
    (m : ∀ i, Measurable (D i)) (hr : r ∈ S)
    (u : MeasurePreserving (fun z => (past D S (U z),Y z)) M ((μ.map (past D S)).prod ν))
    (w : MeasurePreserving W M μ)
    (early : ∀ i ∈ S, D i ∘ W =ᵐ[M] D i ∘ U)
    (total : D b ∘ W =ᵐ[M] fun z => Config.join (D r (U z),Y z)) :
    μ.map (past D (insert b S)) = ((μ.map (past D S)).prod ν).map (extend r b) := by
  have left : MeasurePreserving (past D (insert b S) ∘ W) M (μ.map (past D (insert b S))) :=
    (MeasurePreserving.mk (past_meas m _) rfl).comp w
  have right := (MeasurePreserving.mk (extend_meas r b) (μa := (μ.map (past D S)).prod ν) rfl).comp u
  rw [← left.map_eq,← right.map_eq]
  apply Measure.map_congr
  have e (i : S) : D i ∘ W =ᵐ[M] D i ∘ U := early i.val i.property
  filter_upwards [ae_all_iff.mpr e,total] with z hz a
  exact extended (D := D) hr (fun i hi => hz ⟨i,hi⟩) a

end UniversalPoisson.Rain
