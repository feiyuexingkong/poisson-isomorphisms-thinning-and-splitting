module

public import PathStep

@[expose] public section

/-!
# Derivative bounds imply local two-point Lipschitz estimates
-/

open Bundle Bornology Set MeasureTheory Manifold Filter Metric TopologicalSpace
open scoped ENNReal NNReal ContDiff Topology

noncomputable section
namespace Homogeneous

variable {M : Type*} [MetricSpace M]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ,E) x)]
  [IsRiemannianManifold 𝓘(ℝ,E) M]
variable {N F : Type*} [MetricSpace N] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [ChartedSpace F N] [RiemannianBundle (fun y : N => TangentSpace 𝓘(ℝ,F) y)]
  [IsRiemannianManifold 𝓘(ℝ,F) N]

set_option backward.isDefEq.respectTransparency false in
omit [IsRiemannianManifold 𝓘(ℝ,E) M] in
lemma path_estimate (f : M → N) (γ : ℝ → M)
    (c : ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,E) 1 γ (Icc 0 1))
    (h : ∀ t ∈ Icc (0:ℝ) 1, ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,F) 1 f (γ t) ∧
      ∀ v, ‖(mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f (γ t)) v‖ ≤ D * ‖v‖) :
    edist (f (γ 0)) (f (γ 1)) ≤ ENNReal.ofReal D * pathELength 𝓘(ℝ,E) γ 0 1 := by
  rw [IsRiemannianManifold.out (I:=𝓘(ℝ,F))]
  have c' : ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,F) 1 (f ∘ γ) (Icc 0 1) :=
    fun t ht => (h t ht).1.comp_contMDiffWithinAt t (c t ht)
  apply (riemannianEDist_le_pathELength c' rfl rfl zero_le_one).trans
  rw [pathELength_eq_lintegral_mfderivWithin_Icc,pathELength_eq_lintegral_mfderivWithin_Icc,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_mono' measurableSet_Icc
  intro t ht
  have he := mfderiv_comp_mfderivWithin t ((h t ht).1.mdifferentiableAt one_ne_zero)
    (c.mdifferentiableOn one_ne_zero t ht) (by
      rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
      exact uniqueDiffOn_Icc zero_lt_one t ht)
  rw [he,← ofReal_norm,← ofReal_norm,
    ← ENNReal.ofReal_mul D_pos.le]
  exact ENNReal.ofReal_le_ofReal ((h t ht).2 _)

/-- Near-minimal paths joining two points of a smaller ball stay
inside the original ball. Apply the derivative bound along such paths. -/
theorem lip_chart (f : M → N) (o : M)
    (h : ∀ᶠ x in 𝓝 o, ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,F) 1 f x ∧
      ∀ v, ‖(mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f x) v‖ ≤ D * ‖v‖) :
    ∃ r : ℝ, 0 < r ∧ ∀ x y : M, dist x o ≤ r → dist y o ≤ r →
      dist (f x) (f y) ≤ D * dist x y := by
  obtain ⟨R,hR,sub⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨R/5,by positivity,?_⟩
  intro x y hx hy
  apply le_of_forall_pos_le_add
  intro ε hε
  let δ := min (R/5) (ε/D)
  have hd : 0 < δ := by unfold δ; have := D_pos; positivity
  obtain ⟨γ,a,b,c,l⟩ := near_path (E:=E) x y hd
  have room (t) (ht : t ∈ Icc (0:ℝ) 1) : γ t ∈ ball o R := by
    have le : edist x (γ t) < ENNReal.ofReal (dist x y + δ) := by
      rw [IsRiemannianManifold.out (I:=𝓘(ℝ,E))]
      exact lt_of_le_of_lt ((riemannianEDist_le_pathELength
        (c.mono (Icc_subset_Icc le_rfl ht.2)) a rfl ht.1).trans
          (pathELength_mono le_rfl ht.2)) l
    rw [edist_dist,ENNReal.ofReal_lt_ofReal_iff (by positivity)] at le
    exact mem_ball.mpr (by linarith [dist_triangle_right x y o,dist_triangle_left (γ t) o x,
      show δ ≤ R/5 from min_le_left _ _])
  have e := (path_estimate f γ c (fun t ht => sub (room t ht))).trans
    (mul_le_mul_right l.le (ENNReal.ofReal D))
  rw [a,b,edist_dist,← ENNReal.ofReal_mul D_pos.le,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg D_pos.le (by positivity))] at e
  have le := (le_div_iff₀ D_pos).mp (show δ ≤ ε/D from min_le_right _ _)
  linarith

end Homogeneous
