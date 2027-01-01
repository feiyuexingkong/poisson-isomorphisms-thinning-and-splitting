module

public import TangentCoordinates

@[expose] public section

/-!
# Uniform almost Euclidean coordinates and interpolation for homogeneous manifolds
-/

open Bundle Bornology Set MeasureTheory Manifold Filter Metric TopologicalSpace
open scoped ENNReal NNReal ContDiff Topology

noncomputable section
namespace Homogeneous

variable {M : Type*} [MetricSpace M]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

lemma local_model_of_maps (o : M) (q : M → V) (p : V → M) (cq : ContinuousAt q o)
    (lp : ∀ᶠ x in 𝓝 o, p (q x) = x) (rq : ∀ᶠ z in 𝓝 (q o), q (p z) = z)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (up : ∀ x y, dist x o ≤ a → dist y o ≤ a → dist (q x) (q y) ≤ D * dist x y)
    (lo : ∀ u v, dist u (q o) ≤ b → dist v (q o) ≤ b → dist (p u) (p v) ≤ D * dist u v) :
    ∃ r : ℝ, 0 < r ∧ Nonempty (ModelAt V o r) := by
  have h : ∀ᶠ x in 𝓝 o, dist x o ≤ a ∧ dist (q x) (q o) ≤ b ∧ p (q x) = x := by
    filter_upwards [closedBall_mem_nhds o ha,cq.preimage_mem_nhds
      (closedBall_mem_nhds (q o) hb),lp] with x hx hy hz
    exact ⟨hx,hy,hz⟩
  obtain ⟨s,hs,gs⟩ := nhds_basis_closedBall.eventually_iff.mp h
  obtain ⟨t,ht,gt⟩ := nhds_basis_closedBall.eventually_iff.mp rq
  refine ⟨min s (min t b),by positivity,⟨⟨q,?_,?_,?_⟩⟩⟩
  · intro x y hx hy
    exact up x y (gs (mem_closedBall.mpr (le_trans hx (min_le_left _ _)))).1
      (gs (mem_closedBall.mpr (le_trans hy (min_le_left _ _)))).1

  · intro x y hx hy
    obtain ⟨_,dx,ex⟩ := gs (mem_closedBall.mpr (le_trans hx (min_le_left _ _)))
    obtain ⟨_,dy,ey⟩ := gs (mem_closedBall.mpr (le_trans hy (min_le_left _ _)))
    simpa only [ex,ey] using lo _ _ dx dy
  · intro z hz
    obtain ⟨_,ht',hb'⟩ := by simpa only [le_min_iff] using hz
    refine ⟨p z,gt (mem_closedBall.mpr ht'),?_⟩
    simpa only [lp.self_of_nhds] using lo z (q o) hb' (by rw [dist_self]; exact hb.le)

lemma ModelAt.move {x y : M} {r : ℝ} (P : ModelAt V x r)
    (g : M ≃ᵢ M) (e : g x = y) : Nonempty (ModelAt V y r) := by
  subst y
  have t (z) : dist (g.symm z) x = dist z (g x) := by rw [← g.dist_eq,g.apply_symm_apply]
  refine ⟨⟨P.q ∘ g.symm,?_,?_,?_⟩⟩
  · intro u v hu hv
    simpa only [Function.comp_apply,g.symm.dist_eq] using
      P.upper (g.symm u) (g.symm v) (by rwa [t]) (by rwa [t])
  · intro u v hu hv
    simpa only [Function.comp_apply,g.symm.dist_eq] using
      P.lower (g.symm u) (g.symm v) (by rwa [t]) (by rwa [t])
  simp only [Function.comp_apply,g.symm_apply_apply]
  intro z hz
  obtain ⟨u,hu,du⟩ := P.lift z hz
  exact ⟨g u,by rwa [g.symm_apply_apply],by rwa [g.dist_eq]⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ,E) x)]
  [IsRiemannianManifold 𝓘(ℝ,E) M]

namespace TangentChart

variable (E)

include E in
theorem proper [FiniteDimensional ℝ E] (o : M)
    (trans : ∀ x, ∃ g : M ≃ᵢ M, g o = x) : ProperSpace M := by
  have := FiniteDimensional.proper ℝ E
  have := ChartedSpace.locallyCompactSpace E M
  exact proper_of_motions (riemannian_step (E:=E)) o trans

variable [IsManifold 𝓘(ℝ,E) 1 M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace 𝓘(ℝ,E) x)]

theorem model (o : M) (trans : ∀ x, ∃ g : M ≃ᵢ M, g o = x) :
    ∃ r : ℝ, 0 < r ∧ ∀ x : M, Nonempty (ModelAt (TangentSpace 𝓘(ℝ,E) o) x r) := by
  obtain ⟨a,ha,f⟩ := lip_chart _ _ (front_bound E o)
  obtain ⟨b,hb,g⟩ := lip_chart _ _ (reverse_bound E o)
  have lp : ∀ᶠ x in 𝓝 o, reverse E o (front E o x) = x := by
    filter_upwards [chart_source_mem_nhds E o] with x hx using left E o x hx
  have rq : ∀ᶠ z in 𝓝 (front E o o), front E o (reverse E o z) = z := by
    filter_upwards [inner_target E o] with z hz using right E o z hz
  obtain ⟨r,hr,⟨P⟩⟩ := local_model_of_maps o _ _ (forward_smooth E o) lp rq ha hb f g
  exact ⟨r,hr,fun x => (trans x).elim (fun g hg => P.move g hg)⟩

end TangentChart
end Homogeneous
