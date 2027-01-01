module

public import CodeMarked

@[expose] public section

/-! # Conditional inversion and reflection for the actual segment disintegration -/
open MeasureTheory Set Filter Function
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry.Segment

variable {E : Type*} [MeasurableSpace E]


open ProbabilityTheory UniversalPoisson.Codes
open scoped ProbabilityTheory

variable [StandardBorelSpace E] [Nonempty E] {μ : Measure E} [IsProbabilityMeasure μ]
    {s u : E → ℝ} {φ : E → E}

lemma condition_uniform (ms : Measurable s) (mu : Measurable u)
    (h : μ.map (fun x => (s x,u x)) = (μ.map s).prod unitLaw) :
    ∀ᵐ t ∂μ.map s, MeasurePreserving u (condDistrib id s μ t) unitLaw := by
  have eq : condDistrib u s μ =ᵐ[μ.map s] Kernel.const ℝ unitLaw := by
    apply condDistrib_ae_eq_of_measure_eq_compProd_of_measurable ms mu
    rw [Measure.compProd_const,h]
  have cp : condDistrib u s μ =ᵐ[μ.map s] (condDistrib id s μ).map u :=
    condDistrib_comp ms.aemeasurable measurable_id.aemeasurable mu
  filter_upwards [cp.symm.trans eq] with t ht
  rw [Kernel.map_apply _ mu,Kernel.const_apply] at ht
  exact ⟨mu,ht⟩

lemma condition_reflection (ms : Measurable s) (m : MeasurePreserving φ μ μ)
    (h : ∀ a, s (φ a) = s a) :
    ∀ᵐ t ∂μ.map s, MeasurePreserving φ (condDistrib id s μ t) (condDistrib id s μ t) := by
  have cp : condDistrib φ s μ =ᵐ[μ.map s] (condDistrib id s μ).map φ :=
    condDistrib_comp ms.aemeasurable measurable_id.aemeasurable m.measurable
  have eq : condDistrib φ s μ =ᵐ[μ.map s] condDistrib id s μ := by
    apply condDistrib_ae_eq_of_measure_eq_compProd_of_measurable ms m.measurable
    rw [compProd_map_condDistrib ms.aemeasurable measurable_id.aemeasurable]
    conv => rhs; arg 2; rw [← m.map_eq]
    rw [Measure.map_map (ms.prodMk measurable_id) m.measurable]
    simp only [Function.comp_def,id_eq,h]
  filter_upwards [cp.symm.trans eq] with t ht
  rw [Kernel.map_apply _ m.measurable] at ht
  exact ⟨m.measurable,ht⟩

/-- Every compression constructed above is an isomorphism on almost every
individual fiber, with its actual regular conditional law. -/
theorem Compression.fiber (c : Compression μ s) (ms : Measurable s) :
    ∀ᵐ t ∂μ.map s,
      (∀ᵐ x ∂condDistrib id s μ t, s x = t) ∧
      MeasurePreserving c.write (condDistrib id s μ t) unitLaw ∧
      MeasurePreserving (fun u => c.read (t,u)) unitLaw (condDistrib id s μ t) ∧
      (∀ᵐ x ∂condDistrib id s μ t, c.read (t,c.write x) = x) ∧
      (∀ᵐ u ∂unitLaw, s (c.read (t,u)) = t ∧ c.write (c.read (t,u)) = u) := by
  have mw : Measurable c.write := measurable_snd.comp c.store.measurable
  have graph : ∀ᵐ z ∂((μ.map s) ⊗ₘ condDistrib id s μ),
      s z.2 = z.1 ∧ c.read (z.1,c.write z.2) = z.2 := by
    rw [compProd_map_condDistrib ms.aemeasurable measurable_id.aemeasurable]
    have mp : MeasurableSet {z : ℝ × E |
        s z.2 = z.1 ∧ c.read (z.1,c.write z.2) = z.2} :=
      (measurableSet_eq_fun (ms.comp measurable_snd) measurable_fst).inter
        (measurableSet_eq_fun
          (c.recover.measurable.comp (measurable_fst.prodMk (mw.comp measurable_snd)))
          measurable_snd)
    rw [ae_map_iff (ms.prodMk measurable_id).aemeasurable mp]
    exact c.original.mono fun _ h => ⟨rfl,h⟩
  filter_upwards [Measure.ae_ae_of_ae_compProd graph,
    condition_uniform ms mw c.store.map_eq] with t h m
  have mr : Measurable (fun u => c.read (t,u)) :=
    c.recover.measurable.comp measurable_prodMk_left
  have g : (fun u => c.read (t,u)) ∘ c.write =ᵐ[condDistrib id s μ t] id :=
    h.mono fun _ e => e.2
  refine ⟨h.mono fun _ e => e.1,m,⟨mr,?_⟩,g,?_⟩
  · rw [← m.map_eq,Measure.map_map mr mw,Measure.map_congr g,Measure.map_id]
  rw [← m.map_eq]
  have a : MeasurableSet {u | s (c.read (t,u)) = t ∧ c.write (c.read (t,u)) = u} :=
    (measurableSet_eq_fun (ms.comp mr) measurable_const).inter
      (measurableSet_eq_fun (mw.comp mr) measurable_id)
  rw [ae_map_iff mw.aemeasurable a]
  filter_upwards [h] with x hx
  change s x = t ∧ c.read (t,c.write x) = x at hx
  rw [hx.2,hx.1]
  exact ⟨rfl,rfl⟩

end RenewalSymmetry.Segment
