module

public import NearEuclidean

@[expose] public section

/-!
# Properness and exact interpolation by finite covers and path length
-/

open Bundle Bornology Set MeasureTheory Manifold Filter Metric TopologicalSpace
open scoped ENNReal NNReal ContDiff Topology

noncomputable section
namespace Homogeneous

variable {M : Type*} [MetricSpace M]

def ApproxStep (M : Type*) [MetricSpace M] :=
  ∀ x y : M, ∀ d : ℝ, 0 ≤ d → d ≤ dist x y → ∀ ε : ℝ, 0 < ε →
    ∃ z : M, dist x z = d ∧ dist x z + dist z y < dist x y + ε

theorem proper_of_uniform_compact (P : ApproxStep M)
    {r : ℝ} (hr : 0 < r) (K : ∀ x : M, IsCompact (closedBall x r)) : ProperSpace M := by
  constructor
  intro x R
  have steps (n : ℕ) : IsCompact (closedBall x (n*(r/4))) := by
    induction n with
    | zero =>
      simp only [Nat.cast_zero,zero_mul,closedBall_zero]
      exact isCompact_singleton
    | succ n ih =>
      obtain ⟨T,_,fin,cov⟩ := ih.finite_cover_balls (show 0 < r/4 by positivity)
      refine (fin.isCompact_biUnion (f:=fun t => closedBall t r) (fun t _ => K t)).of_isClosed_subset isClosed_closedBall ?_
      intro y hy
      have he := mem_closedBall.mp hy
      rw [Nat.cast_succ,dist_comm] at he
      have ex : ∃ z ∈ closedBall x (n*(r/4)), dist z y ≤ r/2 := by
        by_cases h : dist x y ≤ n*(r/4)
        · exact ⟨y,mem_closedBall.mpr (by rwa [dist_comm]),by rw [dist_self]; positivity⟩
        obtain ⟨z,hz,hd⟩ := P x y _ (by positivity) (le_of_not_ge h) (r/4) (by positivity)
        exact ⟨z,mem_closedBall.mpr (by rw [dist_comm,hz]),by linarith⟩
      obtain ⟨z,hz,hd⟩ := ex
      obtain ⟨t,ht,d⟩ := mem_iUnion₂.mp (cov hz)
      exact mem_iUnion₂.mpr ⟨t,ht,mem_closedBall.mpr
        (by linarith [mem_ball.mp d,dist_triangle_left y t z])⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (R / (r/4))
  exact (steps n).of_isClosed_subset isClosed_closedBall (closedBall_subset_closedBall
    ((div_lt_iff₀ (by positivity : 0 < r/4)).mp hn).le)

theorem proper_of_motions [WeaklyLocallyCompactSpace M] (P : ApproxStep M)
    (o : M) (trans : ∀ x, ∃ g : M ≃ᵢ M, g o = x) : ProperSpace M := by
  obtain ⟨r,hr,hr'⟩ := exists_isCompact_closedBall o
  refine proper_of_uniform_compact P hr (fun x => ?_)
  obtain ⟨g,rfl⟩ := trans x
  rw [← g.image_closedBall]
  exact hr'.image g.continuous

theorem geodesic_of_proper [ProperSpace M] (P : ApproxStep M) : Geodesic M := by
  intro x y d hd he
  obtain ⟨w,hw,_⟩ := P x y d hd he 1 zero_lt_one
  have sw : w ∈ sphere x d := mem_sphere.mpr ((dist_comm w x).trans hw)
  obtain ⟨z,hz,mz⟩ := (isCompact_sphere x d).exists_isMinOn ⟨w,sw⟩
    (f:=fun z => dist z y) (continuous_id.dist continuous_const).continuousOn
  have e := (dist_comm x z).trans (mem_sphere.mp hz)
  refine ⟨z,e,le_antisymm (le_of_forall_pos_lt_add ?_) (by linarith [dist_triangle x z y])⟩
  intro ε hε
  obtain ⟨v,hv,hv'⟩ := P x y d hd he ε hε
  have m : dist z y ≤ dist v y := mz (mem_sphere.mpr ((dist_comm v x).trans hv))
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ,E) x)]
  [IsRiemannianManifold 𝓘(ℝ,E) M]

theorem near_path (x y : M) {ε : ℝ} (hε : 0 < ε) :
    ∃ γ : ℝ → M, γ 0 = x ∧ γ 1 = y ∧ ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,E) 1 γ (Icc 0 1) ∧
      pathELength 𝓘(ℝ,E) γ 0 1 < ENNReal.ofReal (dist x y + ε) := by
  apply exists_lt_of_riemannianEDist_lt
  rw [← IsRiemannianManifold.out,edist_dist,ENNReal.ofReal_lt_ofReal_iff (by positivity)]
  linarith

include E in
theorem riemannian_step : ApproxStep M := by
  intro x y d hd he ε hε
  obtain ⟨γ,a,b,c,l⟩ := near_path (E:=E) x y hε
  have h : ContinuousOn (fun t => dist x (γ t)) (Icc 0 1) :=
    continuous_dist.comp_continuousOn (continuous_const.continuousOn.prodMk c.continuousOn)
  obtain ⟨t,ht,eq⟩ := intermediate_value_Icc zero_le_one h
    (show d ∈ Icc (dist x (γ 0)) (dist x (γ 1)) by rw [a,b,dist_self]; exact ⟨hd,he⟩)
  refine ⟨γ t,eq,?_⟩
  rw [← ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < dist x y + ε),
    ENNReal.ofReal_add dist_nonneg dist_nonneg,← edist_dist,← edist_dist,
    IsRiemannianManifold.out (I:=𝓘(ℝ,E)),IsRiemannianManifold.out (I:=𝓘(ℝ,E))]
  rw [← pathELength_add ht.1 ht.2] at l
  exact lt_of_le_of_lt (add_le_add
    (riemannianEDist_le_pathELength (c.mono (Icc_subset_Icc le_rfl ht.2)) a rfl ht.1)
    (riemannianEDist_le_pathELength (c.mono (Icc_subset_Icc ht.1 le_rfl)) rfl b ht.2)) l

end Homogeneous
