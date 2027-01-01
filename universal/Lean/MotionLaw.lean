module

public import Assembled

@[expose] public section

/-! # Equivariance of the inverse and the open unit ball convention -/
open Set Function Metric MeasureTheory Filter Bornology
open scoped NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Local
open Config Sites Clusters Levels Frames Codes UniversalPoisson.Tree UniversalPoisson.Tree.Forest

variable {d : ℕ} [NeZero d] {r b : ℝ≥0} {μ ν : Measure (Process d)}

def IsometricFactor (μ : Measure (Process d)) (F : Process d → Process d) :=
  ∀ g : Space d ≃ᵢ Space d, ∀ᵐ x ∂μ, F (carry g x) = carry g (F x)

variable {F G : Process d → Process d}

omit [NeZero d] in
theorem IsometricFactor.translations (e : IsometricFactor μ F) : Commuting μ F :=
  fun a => e (IsometryEquiv.addLeft a)

omit [NeZero d] in
theorem IsometricFactor.reverse (e : IsometricFactor μ F) (P : Poisson volume r μ)
    (h : IsoAt μ ν F) (m : Measurable G) (l : ∀ᵐ x ∂μ, G (F x) = x) :
    IsometricFactor ν G := by
  intro g
  have a := h.back_again m l
  have b : MeasurePreserving G ν μ := by
    refine ⟨m,?_⟩
    rw [← h.mp.map_eq,Measure.map_map m h.mp.measurable,
      Measure.map_congr (show G ∘ F =ᵐ[μ] id from l),Measure.map_id]
  filter_upwards [a,b.quasiMeasurePreserving.ae (e g),
    ((invariant P g).comp b).quasiMeasurePreserving.ae l] with y hy h₁ h₂
  change G (F (carry g (G y))) = carry g (G y) at h₂
  change F (carry g (G y)) = carry g (F (G y)) at h₁
  rwa [h₁,hy] at h₂

omit [NeZero d] in
theorem centered (a : Finitary (window 0) (window 0) μ F) : Centered μ F := by
  filter_upwards [a] with x h
  obtain ⟨n,l⟩ := h 1
  refine ⟨n+1,fun y e => ?_⟩
  have p : closedBall (0 : Space d) n ⊆ ball 0 ((n+1 : ℕ) : ℝ) :=
    closedBall_subset_ball (by simp)
  have q : ball (0 : Space d) 1 ⊆ closedBall 0 ((1 : ℕ) : ℝ) := by
    rw [Nat.cast_one]
    exact ball_subset_closedBall
  have t : window 0 n y = window 0 n x := by
    exact (cut_cut p y).symm.trans ((congrArg (cut (closedBall 0 (n:ℝ))) e).trans (cut_cut p x))
  exact (cut_cut q (F y)).symm.trans
    ((congrArg (cut (ball 0 1)) (l y t)).trans (cut_cut q (F x)))

end UniversalPoisson.Local
