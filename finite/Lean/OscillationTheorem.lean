module

public import RayBounds
public import FixedBounds

@[expose] public section

/-! # Asymptotic numbers of connected components -/
open MeasureTheory Set Filter Function Real
open scoped Topology
noncomputable section
namespace FinitePoissonSplitting
namespace Oscillation


variable {t : ℝ}

/-- The count is finite on a deleted right neighborhood of zero, and
its equivalent is positive there. No lower intensity cutoff is used. -/
theorem ray_components (p : ThresholdRoot t) :
    (∀ᶠ θ : ℝ in 𝓝[>] 0, (components (ray θ)).Finite) ∧
      Asymptotics.IsEquivalent (𝓝[>] (0:ℝ)) (fun θ => (count (ray θ):ℝ))
        (fun θ => (sPlus t-sMinus t)/√(t*θ)) :=
  ⟨(ray_bounds p).finite p,(ray_bounds p).equivalent p continuous_id (step_zero t)
    (s_order p) (fun _ => step_pos p.pos)⟩

/-- The lower cutoff is fixed before the limit in δ is taken. -/
theorem fixed_components (p : ThresholdRoot t) :
    ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ A ≥ A₀,
      (∀ᶠ δ : ℝ in 𝓝[>] 0, (components (fixed t A δ)).Finite) ∧
      Asymptotics.IsEquivalent (𝓝[>] (0:ℝ)) (fun δ => (count (fixed t A δ):ℝ))
        (fun δ => (sPlus t^2-sMinus t^2)/δ^2) := by
  obtain ⟨A₀,h₀,h⟩ := fixed_bounds p
  refine ⟨A₀,by linarith,?_⟩
  intro A ha
  have v : Tendsto (fun δ : ℝ => δ^2) (𝓝[>] 0) (𝓝 0) := by
    have c : ContinuousAt (fun δ : ℝ => δ^2) 0 := by fun_prop
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0:ℝ)) c.tendsto)
  exact ⟨(h A ha).finite p,(h A ha).equivalent p (by fun_prop) v
    (by simpa using pow_lt_pow_left₀ (s_order p) (sMinus_pos p).le (by decide : 2 ≠ 0))
    (fun _ d => sq_pos_of_pos d)⟩

theorem ray_unbounded (p : ThresholdRoot t) :
    Tendsto (fun θ => (count (ray θ):ℝ)) (𝓝[>] 0) atTop := by
  have d := sub_pos.mpr (s_order p)
  have m := (ray_bounds p).scaled p continuous_id (step_zero t)
  apply tendsto_atTop.mpr
  intro y
  have q : Tendsto (fun θ => y*step t θ) (𝓝[>] 0) (𝓝 0) := by
    simpa using (step_zero t).const_mul y
  filter_upwards [q.eventually_lt m d,eventually_mem_nhdsWithin] with θ h hθ
  exact (lt_of_mul_lt_mul_right h (step_pos p.pos hθ).le).le

end Oscillation

open Oscillation

/-- Theorem 1.2, including eventual finiteness of both counts. -/
theorem oscillation_theorem :
    ∃ t, ThresholdRoot t ∧ (∀ u, ThresholdRoot u → u = t) ∧
      (∀ᶠ θ : ℝ in 𝓝[>] 0, (components (ray θ)).Finite) ∧
      Asymptotics.IsEquivalent (𝓝[>] (0:ℝ)) (fun θ => (count (ray θ):ℝ))
        (fun θ => (sPlus t-sMinus t)/√(t*θ)) ∧
      ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ A ≥ A₀,
        (∀ᶠ δ : ℝ in 𝓝[>] 0, (components (fixed t A δ)).Finite) ∧
        Asymptotics.IsEquivalent (𝓝[>] (0:ℝ)) (fun δ => (count (fixed t A δ):ℝ))
          (fun δ => (sPlus t^2-sMinus t^2)/δ^2) := by
  obtain ⟨t,p,_⟩ := exists_threshold
  exact ⟨t,p,fun _ u => u.unique p,(ray_components p).1,(ray_components p).2,fixed_components p⟩

end FinitePoissonSplitting
