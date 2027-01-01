module

public import Negative

@[expose] public section

/-!
# Conditional support in every finite observation

We first state the conditional-positivity assertion in its event form.
Every observed event of strictly positive probability intersects each
of the two specified count events in strictly positive probability.
-/
open Set Metric Bornology Filter Function MeasureTheory
open scoped NNReal ENNReal
noncomputable section
namespace UniversalPoisson
open Config
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  {η : Measure E} [η.IsAddLeftInvariant] {r s : ℝ≥0} {μ ν : Measure (Config E)}
  {F : Config E → Config E}

variable [ProperSpace E]

/-- The forward rule works at any prescribed source intensity, with
a common output law. There is no measurability assumption in the rate. -/
def Common (η : Measure E) (F : Config E → Config E) (L : Measure (Config E)) : Prop :=
  ∀ t : ℝ≥0, 0 < t → ∃ ρ : Measure (Config E),
    Poisson η t ρ ∧ Centered ρ F ∧ Commuting ρ F ∧ ρ.map F = L

namespace Poisson

variable (P : Poisson η r μ) {B C : Set E}
include P

theorem positive_inter (hr : 0 < r) (mf : Measurable F)
    (e : Commuting μ F) (hu : Common η F (μ.map F))
    (hb : MeasurableSet B) (bb : IsBounded B) (pb : 0 < η B)
    (hc : MeasurableSet C) (bc : IsBounded C)
    {U : Set (Config E)} (hm : MeasurableSet U)
    (hp : 0 < μ ((cut C ∘ F) ⁻¹' U))
    (S : Set ℕ)
    (avoid : ∀ δ : ℝ≥0∞, 0 < δ → ∃ x : ℝ≥0, 0 < x ∧
      ProbabilityTheory.poissonMeasure x Sᶜ < δ) :
    0 < μ ((cut C ∘ F) ⁻¹' U ∩ (count B) ⁻¹' S) := by
  have := P.prob
  by_contra! he
  have hz := le_bot_iff.mp he
  obtain ⟨x,hx,ht⟩ := avoid _ hp
  have hv := ENNReal.toNNReal_pos pb.ne' (P.finite B bb)
  obtain ⟨ν,Q,f',e',ho⟩ := hu _ (div_pos hx hv)
  have := Q.prob
  have hw := Q.stable_cut P hr f' e' e bc
  have hi : (P.windows 0).Stable ν (count B) :=
    (P.windows 0).stable_of_reads (Eventually.of_forall (count_reads 0 bb))
  have hg : ∀ᵐ z ∂μ, ¬(cut C (F z) ∈ U ∧ count B z ∈ S) := by
    rw [ae_iff]
    simp only [not_not]
    exact hz
  have hh : ∀ᵐ z ∂ν, ¬(cut C (F z) ∈ U ∧ count B z ∈ S) :=
    (hw.pair hi).transfer (p := fun q => ¬(q.1 ∈ U ∧ q.2 ∈ S)) (Q.local_ac P hr 0) hg
  have hle : ν ((cut C ∘ F) ⁻¹' U) ≤ ν (count B ⁻¹' Sᶜ) := by
    apply measure_mono_ae
    filter_upwards [hh] with z h hz hz'
    exact h ⟨hz,hz'⟩
  have hm' := (measurable_cut hc) hm
  rw [preimage_comp, ← Measure.map_apply mf hm', ho, Measure.map_apply mf hm',
    ← Measure.map_apply (Q.mcount B hb bb) (Set.to_countable Sᶜ).measurableSet,
    Q.laws B hb bb, div_mul_cancel₀ x hv.ne'] at hle
  exact (not_lt_of_ge hle) ht

/-- Both endpoints of the ambiguity theorem, simultaneously for every
bounded observation, in the event formulation. -/
theorem conditional_support (hr : 0 < r) (mf : Measurable F)
    (e : Commuting μ F) (hu : Common η F (μ.map F))
    (hb : MeasurableSet B) (bb : IsBounded B) (pb : 0 < η B)
    (hc : MeasurableSet C) (bc : IsBounded C)
    {U : Set (Config E)} (hm : MeasurableSet U)
    (hp : 0 < μ ((cut C ∘ F) ⁻¹' U)) :
    0 < μ ((cut C ∘ F) ⁻¹' U ∩ {z | count B z = 0}) ∧
    ∀ m : ℕ, 0 < μ ((cut C ∘ F) ⁻¹' U ∩ {z | m < count B z}) := by
  refine ⟨P.positive_inter hr mf e hu hb bb pb hc bc hm hp {0} (fun _ h => small_mean h),
    fun m => P.positive_inter hr mf e hu hb bb pb hc bc hm hp (Ioi m) ?_⟩
  intro δ hδ
  rw [compl_Ioi]
  exact large_mean hδ m

end Poisson
end UniversalPoisson
