module

public import Decoder
public import CellData

@[expose] public section

/-!
# Recovery by comparison with neighbouring intensities

Only the one-rate identities are needed. No joint realization of the
inverse images or assumption about independent increments is used.
The full record law acts as a common reference measure.
-/
open MeasureTheory Set Function Filter ProbabilityTheory
open scoped NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Tree

section
variable {Ω W : Type*} [MeasurableSpace Ω] [MeasurableSpace W]

def frequent (V : ℕ → W → Prop) : Set W :=
  {w | ∃ᶠ k in atTop, V k w}

theorem measurable_frequent {V : ℕ → W → Prop}
    (m : ∀ k, MeasurableSet {w | V k w}) : MeasurableSet (frequent V) := by
  have e : frequent V = ⋂ i : ℕ, ⋃ k : ℕ, ⋃ _ : i ≤ k, {w | V k w} := by
    ext w
    simp only [frequent,mem_ofPred_eq,mem_iInter,mem_iUnion,exists_prop,frequently_atTop]
  rw [e]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun k =>
    MeasurableSet.iUnion fun _ => m k

/-- An event and the suspected exceptions are both covered by a set
readable from the common record. Under a nearby law this cover fits
inside the event. Let the nearby law vary, not the event. -/
theorem transfer {μ : Measure Ω} [IsFiniteMeasure μ] {F : Ω → W} (mf : Measurable F)
    {A B : Set Ω} (ma : MeasurableSet A)
    (covers : ∀ b : ℝ≥0∞, μ A < b →
      ∃ (ν : Measure Ω) (S : Set W), MeasurableSet S ∧
        μ.map F = ν.map F ∧ B ∪ A ≤ᵐ[μ] F ⁻¹' S ∧ F ⁻¹' S ≤ᵐ[ν] A ∧ ν A < b) :
    B ≤ᵐ[μ] A := by
  rw [ae_subset,measure_sdiff' B ma.nullMeasurableSet (measure_ne_top μ A),
    tsub_eq_zero_iff_le]
  by_contra! lt
  obtain ⟨ν,S,ms,eq,inc,sub,l⟩ := covers _ lt
  have h := measure_mono_ae inc
  rw [← Measure.map_apply mf ms,eq,Measure.map_apply mf ms] at h
  exact l.not_ge (h.trans (measure_mono_ae sub))

/-- Infinitely many bad comparisons disappear if threshold tests
can be bracketed by two close source laws. -/
theorem transfer_trials {μ : Measure Ω} [IsFiniteMeasure μ] {F : Ω → W}
    (mf : Measurable F) {A : Set Ω} (ma : MeasurableSet A) {V : ℕ → W → Prop}
    (covers : ∀ b : ℝ≥0∞, μ A < b →
      ∃ (ν : Measure Ω) (U : ℕ → W → Prop),
        (∀ k, MeasurableSet {w | U k w}) ∧ μ.map F = ν.map F ∧ ν A < b ∧
        (∀ᵐ x ∂μ, (∀ k, V k (F x) → U k (F x)) ∧
          (x ∈ A → ∀ᶠ k in atTop, U k (F x))) ∧
        (∀ᵐ x ∂ν, x ∉ A → ∀ᶠ k in atTop, ¬ U k (F x))) :
    ∀ᵐ x ∂μ, x ∉ A → ∀ᶠ k in atTop, ¬ V k (F x) := by
  have h : F ⁻¹' frequent V ≤ᵐ[μ] A := by
    apply transfer mf ma
    intro b hb
    obtain ⟨ν,U,m,eq,l,i,j⟩ := covers b hb
    refine ⟨ν,frequent U,measurable_frequent m,eq,?_,?_,l⟩
    · filter_upwards [i] with x hx
      rintro (hs | hs)
      · exact (show ∃ᶠ k in atTop, V k (F x) from hs).mono hx.1
      · exact (hx.2 hs).frequently
    · filter_upwards [j] with x hx
      intro hs
      by_contra hn
      exact hs (hx hn)
  filter_upwards [h] with x hx
  intro hn
  by_contra hh
  exact hn (hx hh)

end

end UniversalPoisson.Tree
