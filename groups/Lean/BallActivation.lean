module

public import BallSeed

@[expose] public section

/-!
# Positive activation and the two side laws
-/

open MeasureTheory MeasurableSpace Set Filter Function
open UniversalPoisson.Codes FinitePoissonSplitting IIDCloud
open PoissonGroups PoissonGroups.Binary EquivariantThinning.Cube
open scoped ENNReal

noncomputable section
namespace Homogeneous
variable {E : Type*} [MeasurableSpace E]

variable [StandardBorelSpace E] {ν : Measure E} [IsProbabilityMeasure ν]
   [NullSingletonClass ν] {f g : Cloud E → Cloud E} {a b : ℝ}

lemma splitEvent_positive (h : Scale a b) (s : BlockSplit ν ∅ a b 2 f g) :
    process ν (a+b) (splitEvent f g) ≠ 0 := by
  let B : Set (Cloud E) := Cloud.card ⁻¹' {0}
  have mb : MeasurableSet B := measurable_card (measurableSet_singleton _)
  have : IsProbabilityMeasure (process ν (a+b)) :=
    process_probability ν (by linarith [h.cmin,h.dmin])
  have x : MeasurePreserving f (process ν (a+b)) (process ν a) := ⟨s.left.meas,s.lawA⟩
  have y : MeasurePreserving g (process ν (a+b)) (process ν b) := ⟨s.right.meas,s.lawB⟩
  have sub : (splitEvent f g)ᶜ ⊆ f ⁻¹' B ∪ g ⁻¹' B := by
    intro c hc
    simp only [B,mem_union,mem_preimage,mem_singleton_iff]
    simp only [splitEvent,mem_compl_iff,mem_ofPred_eq] at hc
    omega
  have bound := (measureReal_mono (μ := process ν (a+b)) sub).trans (measureReal_union_le _ _)
  rw [probReal_compl_eq_one_sub (splitEvent_meas s.left.meas s.right.meas),
    x.measureReal_preimage mb.nullMeasurableSet,y.measureReal_preimage mb.nullMeasurableSet] at bound
  have e1 : (process ν a).real B < 1/2 := empty_bound ν h.cmin
  have e2 : (process ν b).real B < 1/2 := empty_bound ν h.dmin
  exact (ENNReal.toReal_pos_iff.mp
    (show 0 < (process ν (a+b)).real (splitEvent f g) by linarith)).1.ne'

theorem shared_seed (ν : Measure E) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (h : Scale a b) (le : b ≤ a) :
    ∃ (u : Source E) (f g : Cloud E → Cloud E),
      process ν (a+b) u.V ≠ 0 ∧ (∀ c, Allocated c (f c) (g c)) ∧
      SideLaw ν (a+b) a u f ∧ SideLaw ν (a+b) b u g := by
  obtain ⟨f,g,k,R,W,hR,hW,e⟩ :=
    prepared_with_seed ν (G := ∅) (fun _ z => z.elim) (fun n _ => ⟨plainCode ν n⟩)
      le_rfl (by linarith [h.cmin]) (by linarith [h.dmin]) (translationPlan h le)
  let u : Source E := ⟨splitEvent f g,fun c => (R c).2.1,
    splitEvent_meas k.left.meas k.right.meas,hR.meas.snd.fst⟩
  refine ⟨u,f,g,splitEvent_positive h k,k.part,
    ⟨k.left.meas,k.left.sub,k.lawA,R,hR,?_,fun _ _ => rfl⟩,
    k.right.meas,k.right.sub,k.lawB,W,hW,?_,?_⟩
  · intro c
    rw [useful,hR.actual,hR.size]
    exact (event_useful k c).1
  · intro c
    rw [useful,hW.actual,hW.size]
    exact (event_useful k c).2
  intro c hc
  exact (e c (((event_useful k c).1.mp hc).2.2) (((event_useful k c).2.mp hc).2.2)).symm

end Homogeneous
