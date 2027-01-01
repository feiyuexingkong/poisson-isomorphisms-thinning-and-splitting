module

public import OscillationScale

@[expose] public section

/-! # Passing from component estimates to asymptotic equivalents -/
open MeasureTheory Set Filter Function Real
open scoped Topology
noncomputable section
namespace FinitePoissonSplitting
namespace Oscillation


variable {t : ℝ} {g r : ℝ → ℝ} {s : ℝ → Set ℝ}

def Bounds (t : ℝ) (g r : ℝ → ℝ) (s : ℝ → Set ℝ) : Prop :=
  ∀ u v w z, Bands t u v w z → ∀ᶠ x : ℝ in 𝓝[>] 0, (components (s x)).Finite ∧
    g w - g v - 6*r x ≤ (count (s x) : ℝ)*r x ∧
    (count (s x) : ℝ)*r x ≤ g z - g u + 6*r x

lemma Bounds.finite (h : Bounds t g r s) (p : ThresholdRoot t) :
    ∀ᶠ x : ℝ in 𝓝[>] 0, (components (s x)).Finite := by
  obtain ⟨u,v,w,z,b⟩ := exists_bands p
  exact (h u v w z b).mono fun _ e => e.1

lemma small_band (p : ThresholdRoot t) :
    ∀ᶠ y : ℝ in 𝓝[>] 0,
      Bands t (sMinus t-y) (sMinus t+y) (sPlus t-y) (sPlus t+y) := by
  filter_upwards [eventually_mem_nhdsWithin,
    (gt_mem_nhds (sMinus_pos p) : ∀ᶠ y in 𝓝 (0:ℝ), y < sMinus t).filter_mono nhdsWithin_le_nhds,
    (gt_mem_nhds (show 0 < (sPlus t - sMinus t)/2 by linarith [s_order p]) :
      ∀ᶠ y in 𝓝 (0:ℝ), y < (sPlus t - sMinus t)/2).filter_mono nhdsWithin_le_nhds] with y py l m
  change 0 < y at py
  constructor <;> linarith

lemma Bounds.scaled (h : Bounds t g r s) (p : ThresholdRoot t)
    (cg : Continuous g) (cr : Tendsto r (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun x => (count (s x) : ℝ)*r x) (𝓝[>] 0) (𝓝 (g (sPlus t)-g (sMinus t))) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have ep : ∀ᶠ y : ℝ in 𝓝 0, a < g (sPlus t-y)-g (sMinus t+y) := by
      refine continuousAt_const.eventually_lt (g := fun y => g (sPlus t-y)-g (sMinus t+y))
        (by fun_prop) ?_
      simpa using ha
    obtain ⟨y,by',ey⟩ := ((small_band p).and (ep.filter_mono nhdsWithin_le_nhds)).exists
    have r0 : Tendsto (fun x => g (sPlus t-y)-g (sMinus t+y)-6*r x)
        (𝓝[>] 0) (𝓝 (g (sPlus t-y)-g (sMinus t+y))) := by
      simpa using (tendsto_const_nhds (x := g (sPlus t-y)-g (sMinus t+y))).sub
        (cr.const_mul 6)
    filter_upwards [h _ _ _ _ by',r0.eventually (lt_mem_nhds ey)] with x hx l
    exact lt_of_lt_of_le l hx.2.1
  intro a ha
  have ep : ∀ᶠ y : ℝ in 𝓝 0, g (sPlus t+y)-g (sMinus t-y) < a := by
    refine ContinuousAt.eventually_lt (f := fun y => g (sPlus t+y)-g (sMinus t-y))
      (by fun_prop) continuousAt_const ?_
    simpa using ha
  obtain ⟨y,by',ey⟩ := ((small_band p).and (ep.filter_mono nhdsWithin_le_nhds)).exists
  have r0 : Tendsto (fun x => g (sPlus t+y)-g (sMinus t-y)+6*r x)
      (𝓝[>] 0) (𝓝 (g (sPlus t+y)-g (sMinus t-y))) := by
    simpa using (tendsto_const_nhds (x := g (sPlus t+y)-g (sMinus t-y))).add
      (cr.const_mul 6)
  filter_upwards [h _ _ _ _ by',r0.eventually (gt_mem_nhds ey)] with x hx l
  exact lt_of_le_of_lt hx.2.2 l


lemma Bounds.equivalent (h : Bounds t g r s) (p : ThresholdRoot t)
    (cg : Continuous g) (cr : Tendsto r (𝓝[>] 0) (𝓝 0))
    (pos : g (sMinus t) < g (sPlus t)) (pr : ∀ x, 0 < x → 0 < r x) :
    Asymptotics.IsEquivalent (𝓝[>] (0:ℝ)) (fun x => (count (s x) : ℝ))
      (fun x => (g (sPlus t)-g (sMinus t))/r x) := by
  have d := sub_pos.mpr pos
  rw [Asymptotics.isEquivalent_iff_tendsto_one (by
    filter_upwards [eventually_mem_nhdsWithin] with x hx
    exact (div_pos d (pr x hx)).ne')]
  have f := (h.scaled p cg cr).div_const (g (sPlus t)-g (sMinus t))
  rw [div_self d.ne'] at f
  convert f using 1
  ext x
  rw [Pi.div_apply,div_div_eq_mul_div]

end Oscillation
end FinitePoissonSplitting
