module

public import SO3Action
public import TailHead
public import TailRatio

@[expose] public section

/-!
# Realization of every interval in Corollary 5.6

The underlying compact metric space and the continuous SO(3) action
are fixed. Only the input probability varies.
-/
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace EquivariantThinning
namespace Label
open TV

def Realizes (τ : ℝ) (A : Set ℝ) : Prop :=
  ∃ ν : Measure World, IsProbabilityMeasure ν ∧ NullSingletonClass ν ∧
    (∀ g ∈ action, MeasurePreserving g ν ν) ∧ PairStatistic ν action ∧
    tau ν action = τ ∧ rightLimits (gain ν action) = A

variable {τ η : ℝ}

theorem zero_realization (h : 0 < τ) (u : τ < 1) : Realizes τ {0} := by
  obtain ⟨n,w,r,p,m,hw,s⟩ := finite_weights h u
  let l := tags (Fin (n+1))
  have prob := probability l hw
  have diff := diffuse l w
  have e := (sphere_tau l.injective hw).trans s
  refine ⟨clouds l w,prob,diff,preserving l w,statistic l hw,e,?_⟩
  apply gain_limits_zero (preserving l w) (statistic l hw) (e.symm ▸ h)
  intro a
  obtain ⟨x,hx,h1,h2⟩ := a r p
  rw [sphere_mass l.injective hw] at hx
  exact h2.not_ge (no_small_subsums hw m hx h1)

theorem interval_realization (h : 0 < τ) (u : τ < 1) (a : 0 ≤ η) (b : η ≤ 1) :
    Realizes τ (Icc (η*τ/4) (τ/4)) := by
  obtain ⟨ε,t,n,w,r,p,hw,s,lo,hi⟩ := joined_exists h u a b
  let l := tags (Fin (n+1) ⊕ ℕ)
  have prob := probability l hw
  have diff := diffuse l w
  have e := (sphere_tau l.injective hw).trans s
  refine ⟨clouds l w,prob,diff,preserving l w,statistic l hw,e,?_⟩
  have rts := t.ratio_identity (ν := clouds l w) (G := action) b p
    (by rw [sphere_mass l.injective hw]; exact lo)
    (by rw [sphere_mass l.injective hw]; exact hi)
  rw [gain_limits (preserving l w) (statistic l hw) (e.symm ▸ h),rts.1,rts.2,e,mul_one,
    show τ/4*η = η*τ/4 by ring]

/-- The realization clause, including the concrete continuous action. -/
theorem oscillation_realization :
    CompactSpace World ∧ IsTopologicalGroup SO3 ∧ ContinuousSMul SO3 World ∧
    action = CompactAction.actions SO3 World ∧
    ∀ τ : ℝ, 0 < τ → τ < 1 →
      Realizes τ {0} ∧ ∀ η ∈ Icc (0:ℝ) 1, Realizes τ (Icc (η*τ/4) (τ/4)) :=
  ⟨inferInstance,inferInstance,inferInstance,simultaneous_rotations,
    fun _ h u => ⟨zero_realization h u,fun _ hη => interval_realization h u hη.1 hη.2⟩⟩

end Label
end EquivariantThinning
