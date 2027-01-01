module

public import DensityLimit

@[expose] public section

/-! # Convergence at all arrival times by a simultaneous monotone squeeze -/
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson

theorem monotone_clock {A : ℕ → ℝ → ℝ} (mono : ∀ k, Monotone (A k))
    (lim : ∀ q : ℚ, 0 < (q:ℝ) → Tendsto (fun k => A k q) atTop (𝓝 (q:ℝ)))
    {t : ℝ} (ht : 0 < t) : Tendsto (fun k => A k t) atTop (𝓝 t) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨q,hq,qt⟩ := exists_rat_btwn (max_lt ha ht)
    obtain ⟨aq,pq⟩ := max_lt_iff.mp hq
    filter_upwards [(lim q pq).eventually (lt_mem_nhds aq)] with k hk
    exact lt_of_lt_of_le hk (mono k qt.le)
  · intro b hb
    obtain ⟨q,tq,qb⟩ := exists_rat_btwn hb
    filter_upwards [(lim q (ht.trans tq)).eventually (gt_mem_nhds qb)] with k hk
    exact lt_of_le_of_lt (mono k tq.le) hk

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- No independence is required among different k, nor among times. -/
theorem simultaneous_time {v : ℕ → ℝ≥0} {N : ℕ → ℝ → Ω → ℕ}
    (mon : ∀ k x, Monotone fun t => N k t x)
    (m : ∀ k {t}, 0 < t → Measurable (N k t))
    (law : ∀ k {t : ℝ}, 0 < t →
      μ.map (N k t) = poissonMeasure (t.toNNReal * v k))
    (hp : ∀ k, 0 < v k) (hv : Summable fun k => (v k:ℝ)⁻¹) :
    ∀ᵐ x ∂μ, ∀ t : ℝ, 0 < t →
      Tendsto (fun k => (N k t x:ℝ)/(v k:ℝ)) atTop (𝓝 t) := by
  have hd : ∀ᵐ x ∂μ, ∀ q : ℚ, 0 < (q:ℝ) →
      Tendsto (fun k => (N k q x:ℝ)/(v k:ℝ)) atTop (𝓝 (q:ℝ)) := by
    refine ae_all_iff.mpr fun q => ?_
    by_cases h : 0 < (q:ℝ)
    · have hu := density_limit (N := fun k => N k q) (μ := μ)
        (fun k => m k h) (fun k => law k h) hp hv
      rw [Real.coe_toNNReal _ h.le] at hu
      exact hu.mono fun _ hx _ => hx
    · exact Eventually.of_forall fun _ hx => (h hx).elim
  filter_upwards [hd] with x hx t ht
  refine monotone_clock (A := fun k t => (N k t x:ℝ)/(v k:ℝ)) ?_ hx ht
  exact fun k a b hab => div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (mon k x hab)) (v k).coe_nonneg

end UniversalPoisson
