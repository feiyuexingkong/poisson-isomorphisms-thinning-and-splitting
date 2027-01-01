module

public import Obtained

@[expose] public section

/-!
# Law of all positions on one side and every requested tape
-/

open MeasureTheory MeasurableSpace Set Filter Function
open UniversalPoisson.Codes FinitePoissonSplitting IIDCloud
open PoissonGroups PoissonGroups.Binary EquivariantThinning.Cube
open scoped ENNReal

noncomputable section
namespace Homogeneous
variable {E : Type*} [MeasurableSpace E]
variable {T H : Type*} [MeasurableSpace T] [MeasurableSpace H]
    {μ : Measure T} [IsProbabilityMeasure μ]
    {δ : Measure H} [IsProbabilityMeasure δ]
    {x : T → H} {c : T → ℕ → Cloud E}


variable [StandardBorelSpace E] {ν : Measure E} [IsProbabilityMeasure ν]
    [NullSingletonClass ν] {u : Source E} {f : Cloud E → Cloud E} {j : Requests H}
    {v a : ℝ} [IsProbabilityMeasure (process ν v)] [IsProbabilityMeasure (process ν a)]

theorem SideLaw.tokens (h : SideLaw ν v a u f)
    (m : MeasurePreserving (fun t => (x t,c t)) μ (δ.prod (Series (process ν v))))
    (mj : Measurable (uncurry j))
    (ok : ∀ᵐ t ∂μ, Valid u (request j u (x t) (c t)) (c t)) :
    MeasurePreserving
      (fun t => ((x t,f ∘ c t),issued j u (x t) (c t))) μ
      ((δ.prod (Series (process ν a))).prod (seeds ℕ)) := by
  obtain ⟨R,r,e,g⟩ := h.data
  let w := fun t => request j u (x t) (c t)
  have mw : Measurable w := request_meas u mj m.measurable.fst m.measurable.snd
  have orig := reported r.meas m
  have rand := renewal r.meas (r.fresh v) m
  have mp : MeasurePreserving f (process ν v) (process ν a) := ⟨h.meas,h.mp⟩
  have left : MeasurePreserving (fun t => (x t,f ∘ c t)) μ (δ.prod (Series (process ν a))) :=
    ((MeasurePreserving.id δ).prod (coords (I := ℕ) fun _ => mp)).comp m
  have mix : MeasurePreserving (fun d : T × (ℕ → ℝ) => (d.1,send d.2 (w d.1)))
      (μ.prod (seeds ℕ)) (μ.prod (seeds ℕ)) := by
    apply fiber_mp (send_meas measurable_snd (mw.comp measurable_fst))
    filter_upwards [ok] with t ht using (send_law ht.1).map_eq
  have real := (left.prod (MeasurePreserving.id (seeds ℕ))).comp mix
  let G := outputs (E := E) j
  have mg : Measurable G := outputs_meas mj
  have ea : (fun t => ((x t,f ∘ c t),issued j u (x t) (c t))) =ᵐ[μ]
      G ∘ (fun t => (x t,compileReports R (c t))) := by
    filter_upwards [ok] with t ht using (report_actual R r e g ht).symm
  have eb : G ∘ (fun d : T × (ℕ → ℝ) =>
      (x d.1,reroll ν (observed (compileReports R (c d.1)),d.2))) =ᵐ[μ.prod (seeds ℕ)]
      (fun d => ((x d.1,f ∘ c d.1),send d.2 (w d.1))) := by
    filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae ok] with d hd
    exact report_fresh R r e hd d.2
  refine ⟨left.measurable.prodMk
    (issued_meas u mj m.measurable.fst m.measurable.snd),?_⟩
  rw [Measure.map_congr ea,← Measure.map_map mg orig.measurable,orig.map_eq,
    ← rand.map_eq,Measure.map_map mg rand.measurable,Measure.map_congr eb]
  exact real.map_eq

end Homogeneous
