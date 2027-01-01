module

public import AdjacentLaw

@[expose] public section

/-!
# Simultaneous calibration without a coupling assumption

Fix a target count Z. A common record provides monotone maps from
ancestor counts to the target count, simultaneously almost surely at
each rate. The only limit assumption concerns the densities at the
ancestors. Continuity of the target count cdf gives eventual exact
recovery of Z.
-/
open MeasureTheory Set Filter Function
open scoped NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Tree

variable {Ω W : Type*} [MeasurableSpace Ω] [MeasurableSpace W]

structure CommonCounts (P : ℝ → Measure Ω) (F : Ω → W) (N : ℕ → Ω → ℕ)
    (Z : Ω → ℕ) (v : ℕ → ℝ) (D : W → ℕ → ℕ → ℕ) : Prop where
  prob : ∀ r, 0 < r → IsProbabilityMeasure (P r)
  record : Measurable F
  target : Measurable Z
  trial : ∀ k n, Measurable (fun w => D w k n)
  pos : ∀ k, 0 < v k
  common : ∀ r, 0 < r → ∀ t, 0 < t → (P r).map F = (P t).map F
  cdf : ∀ m r, 0 < r → ContinuousAt (fun t => P t (Z ⁻¹' Iic m)) r
  exactCounts : ∀ r, 0 < r → ∀ᵐ x ∂P r, ∀ k, D (F x) k (N k x) = Z x
  mono : ∀ r, 0 < r → ∀ᵐ x ∂P r, ∀ k, Monotone (D (F x) k)
  density : ∀ r, 0 < r → ∀ᵐ x ∂P r,
    Tendsto (fun k => (N k x:ℝ) / v k) atTop (𝓝 r)

namespace CommonCounts
variable {P : ℝ → Measure Ω} {F : Ω → W} {N : ℕ → Ω → ℕ} {Z : Ω → ℕ}
    {v : ℕ → ℝ} {D : W → ℕ → ℕ → ℕ}
    (c : CommonCounts P F N Z v D) {r s : ℝ}

include c

theorem tail (m : ℕ) (hr : 0 < r) :
    ContinuousAt (fun t => P t (Z ⁻¹' Ioi m)) r := by
  have e : ∀ᶠ t in 𝓝 r, P t (Z ⁻¹' Ioi m) = 1 - P t (Z ⁻¹' Iic m) := by
    filter_upwards [lt_mem_nhds hr] with t ht
    have := c.prob t ht
    rw [← compl_Iic,preimage_compl,measure_compl
      (c.target measurableSet_Iic) (measure_ne_top _ _),measure_univ]
  have h : Tendsto (fun t => 1 - P t (Z ⁻¹' Iic m)) (𝓝 r)
      (𝓝 (1 - P r (Z ⁻¹' Iic m))) :=
    (ENNReal.tendsto_sub (Or.inl ENNReal.one_ne_top)).comp
      (tendsto_const_nhds.prodMk_nhds (c.cdf m r hr).tendsto)
  unfold ContinuousAt
  change Tendsto _ _ (𝓝 (P r (Z ⁻¹' Ioi m)))
  rw [show P r (Z ⁻¹' Ioi m) = _ from e.self_of_nhds]
  exact h.congr' (EventuallyEq.symm e)

theorem large_trial (hr : 0 < r) (hrs : r < s) :
    ∀ᵐ x ∂P r, ∀ᶠ k in atTop, Z x ≤ D (F x) k ⌊s*v k⌋₊ := by
  filter_upwards [c.exactCounts r hr,c.mono r hr,c.density r hr] with x hx hm hd
  filter_upwards [hd.eventually (gt_mem_nhds hrs)] with k hk
  rw [← hx k]
  exact hm k (Nat.le_floor ((div_lt_iff₀ (c.pos k)).mp hk).le)

theorem small_trial (hr : 0 < r) (hsr : s < r) :
    ∀ᵐ x ∂P r, ∀ᶠ k in atTop, D (F x) k ⌊s*v k⌋₊ ≤ Z x := by
  filter_upwards [c.exactCounts r hr,c.mono r hr,c.density r hr] with x hx hm hd
  filter_upwards [hd.eventually (lt_mem_nhds hsr)] with k hk
  rw [← hx k]
  exact hm k (Nat.floor_le_of_le ((lt_div_iff₀ (c.pos k)).mp hk).le)


theorem eventually_high_test (m : ℕ) (hr : 0 < r) :
    ∀ᵐ x ∂P r, Z x ≤ m → ∀ᶠ k in atTop, D (F x) k ⌊r*v k⌋₊ ≤ m := by
  have := c.prob r hr
  have test : ∀ᵐ x ∂P r, x ∉ Z ⁻¹' Ioi m →
      ∀ᶠ k in atTop, ¬ m < D (F x) k ⌊r*v k⌋₊ := by
    apply transfer_trials c.record (c.target measurableSet_Ioi)
      (V := fun k w => m < D w k ⌊r*v k⌋₊)
    intro b hb
    have h : ∀ᶠ t in 𝓝 r, P t (Z ⁻¹' Ioi m) < b :=
      (c.tail m hr).eventually (gt_mem_nhds hb)
    have ht' : ∀ᶠ t in 𝓝[>] r, r < t ∧ P t (Z ⁻¹' Ioi m) < b := by
      filter_upwards [self_mem_nhdsWithin,h.filter_mono nhdsWithin_le_nhds] with t ht ht2
      exact ⟨ht,ht2⟩
    obtain ⟨t,hrt,ht⟩ := ht'.exists
    obtain ⟨s,hrs,hst⟩ := exists_between (show r < t from hrt)
    refine ⟨P t,fun k w => m < D w k ⌊s*v k⌋₊,fun k => c.trial k _ measurableSet_Ioi,
      c.common r hr t (hr.trans hrt),ht,?_,?_⟩
    · filter_upwards [c.mono r hr,c.large_trial hr hrs] with x hm hl
      refine ⟨fun k hk => hk.trans_le (hm k (Nat.floor_mono
        (mul_le_mul_of_nonneg_right hrs.le (c.pos k).le))),fun hx => ?_⟩
      exact hl.mono fun k hk => lt_of_lt_of_le (show m < Z x from hx) hk
    · filter_upwards [c.small_trial (hr.trans hrt) hst] with x hl
      intro hnot
      exact hl.mono fun k hk he => hnot (lt_of_lt_of_le he hk)
  simpa only [mem_preimage,mem_Ioi,not_lt] using test

theorem eventually_low_test (m : ℕ) (hr : 0 < r) :
    ∀ᵐ x ∂P r, m < Z x → ∀ᶠ k in atTop, m < D (F x) k ⌊r*v k⌋₊ := by
  have := c.prob r hr
  have test : ∀ᵐ x ∂P r, x ∉ Z ⁻¹' Iic m →
      ∀ᶠ k in atTop, ¬ D (F x) k ⌊r*v k⌋₊ ≤ m := by
    apply transfer_trials c.record (c.target measurableSet_Iic)
      (V := fun k w => D w k ⌊r*v k⌋₊ ≤ m)
    intro b hb
    have h : ∀ᶠ t in 𝓝 r, P t (Z ⁻¹' Iic m) < b :=
      (c.cdf m r hr).eventually (gt_mem_nhds hb)
    have h0 : ∀ᶠ t in 𝓝 r, 0 < t := lt_mem_nhds hr
    have ht' : ∀ᶠ t in 𝓝[<] r, t < r ∧ 0 < t ∧ P t (Z ⁻¹' Iic m) < b := by
      filter_upwards [self_mem_nhdsWithin,(h0.and h).filter_mono nhdsWithin_le_nhds] with t ht ht2
      exact ⟨ht,ht2⟩
    obtain ⟨t,htr,ht0,ht⟩ := ht'.exists
    obtain ⟨s,hts,hsr⟩ := exists_between (show t < r from htr)
    refine ⟨P t,fun k w => D w k ⌊s*v k⌋₊ ≤ m,fun k => c.trial k _ measurableSet_Iic,
      c.common r hr t ht0,ht,?_,?_⟩
    · filter_upwards [c.mono r hr,c.small_trial hr hsr] with x hm hl
      refine ⟨fun k hk => le_trans (hm k (Nat.floor_mono
        (mul_le_mul_of_nonneg_right hsr.le (c.pos k).le))) hk,fun hx => ?_⟩
      exact hl.mono fun k hk => hk.trans (show Z x ≤ m from hx)
    · filter_upwards [c.large_trial ht0 hts] with x hl
      intro hnot
      exact hl.mono fun k hk he => hnot (hk.trans he)
  simpa only [mem_preimage,mem_Iic,not_le] using test

theorem calibrated (hr : 0 < r) :
    ∀ᵐ x ∂P r, ∀ᶠ k in atTop, D (F x) k ⌊r*v k⌋₊ = Z x := by
  filter_upwards [ae_all_iff.mpr (fun m => c.eventually_high_test m hr),
    ae_all_iff.mpr (fun m => c.eventually_low_test m hr)] with x a b
  have hu := a (Z x) le_rfl
  by_cases hz : Z x = 0
  · filter_upwards [hu] with k hk
    omega
  filter_upwards [hu,b (Z x-1) (by omega)] with k hk hl
  omega

theorem decoded (hr : 0 < r) :
    ∀ᵐ x ∂P r, Rain.decode r v (D (F x)) = Z x :=
  (c.calibrated hr).mono fun _ h => Rain.eventualValue_eq h

end CommonCounts
end UniversalPoisson.Tree
