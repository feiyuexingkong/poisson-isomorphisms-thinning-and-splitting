module

public import HyperbolicRays
public import Riemannian

@[expose] public section

/-!
# Full isometry splitting and isomorphism for the explicit real hyperboloid
-/

open Real Metric Set Function
open scoped Topology RealInnerProductSpace

noncomputable section
namespace Homogeneous

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

namespace Hyperbolic

private lemma cosh_diff_bound {s t r : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (sr : s ≤ r)
    (tr : t ≤ r) : |cosh s - cosh t| ≤ sinh r * |s-t| := by
  wlog h : t ≤ s generalizing s t
  · rw [abs_sub_comm,abs_sub_comm s t]
    exact this ht hs tr sr (le_of_not_ge h)
  rcases h.eq_or_lt with e|e
  · rw [e,sub_self,sub_self,abs_zero,mul_zero]
  obtain ⟨c,hc,hc'⟩ := exists_hasDerivAt_eq_slope cosh sinh e continuous_cosh.continuousOn
    (fun x _ => hasDerivAt_cosh x)
  have l := (cosh_strictMonoOn.monotoneOn (mem_Ici.mpr ht) (mem_Ici.mpr hs) h)
  rw [abs_of_nonneg (sub_nonneg.mpr l),abs_of_nonneg (sub_nonneg.mpr h),
    ← (eq_div_iff (sub_pos.mpr e).ne').mp hc']
  exact mul_le_mul_of_nonneg_right (sinh_le_sinh.mpr (hc.2.le.trans sr)) (sub_nonneg.mpr h)

private lemma sinh_bound {s r : ℝ} (hs : 0 ≤ s) (sr : s ≤ r) :
    sinh s ≤ cosh r * s := by
  rcases hs.eq_or_lt with e|e
  · simp [← e]
  obtain ⟨c,hc,hc'⟩ := exists_hasDerivAt_eq_slope sinh cosh e continuous_sinh.continuousOn
    (fun x _ => hasDerivAt_sinh x)
  rw [sinh_zero,sub_zero,sub_zero] at hc'
  rw [← (eq_div_iff e.ne').mp hc']
  exact mul_le_mul_of_nonneg_right
    (cosh_strictMonoOn.monotoneOn (mem_Ici.mpr hc.1.le) (mem_Ici.mpr (hs.trans sr))
      (hc.2.le.trans sr)) hs

lemma coord_bound {r : ℝ} (hd : cosh r ^ 2 + sinh r ^ 2 ≤ D ^ 2)
    (x y : Hyperbolic V) (hx : dist x base ≤ r) (hy : dist y base ≤ r) :
    dist x.coord y.coord ≤ D * dist x y := by
  apply le_of_sq_le_sq _ (mul_nonneg D_pos.le dist_nonneg)
  have h1 : 2*sinh (dist x y/2) ≤ cosh r * dist x y := by
    have le : dist x y/2 ≤ r := by linarith [dist_triangle_right x y base]
    linarith [sinh_bound (by positivity) le]
  have h2 : |height x - height y| ≤ sinh r * dist x y := by
    have h := cosh_diff_bound dist_nonneg dist_nonneg hx hy
    rw [dist_comm x,dist_comm y,cosh_radius,cosh_radius] at h
    rw [dist_comm base x,dist_comm base y] at h
    exact h.trans (mul_le_mul_of_nonneg_left (abs_dist_sub_le x y base)
      (sinh_nonneg_iff.mpr (dist_nonneg.trans hx)))
  have h1' := pow_le_pow_left₀
    (mul_nonneg (by norm_num) (sinh_nonneg_iff.mpr (by positivity))) h1 2
  have h2' := pow_le_pow_left₀ (abs_nonneg _) h2 2
  rw [sq_abs] at h2'
  rw [distance_identity]
  linarith only [h1',h2',mul_le_mul_of_nonneg_right hd (sq_nonneg (dist x y))]

theorem local_model : ∃ r : ℝ, 0 < r ∧
    ∀ x : Hyperbolic V, Nonempty (ModelAt V x r) := by
  have op : IsOpen {t : ℝ | cosh t ^ 2 + sinh t ^ 2 < D ^ 2} :=
    isOpen_lt ((continuous_cosh.pow 2).add (continuous_sinh.pow 2)) continuous_const
  have e : (0:ℝ) ∈ {t : ℝ | cosh t ^ 2 + sinh t ^ 2 < D ^ 2} := by
    simp only [mem_ofPred_eq,cosh_zero,sinh_zero]
    nlinarith [one_lt_D]
  obtain ⟨ε,hε,h⟩ := Metric.mem_nhds_iff.mp (op.mem_nhds e)
  let r := ε/2
  have hr : 0 < r := half_pos hε
  have hd : cosh r ^ 2 + sinh r ^ 2 < D ^ 2 := h (mem_ball.mpr
    (by rw [dist_zero_right,Real.norm_eq_abs,abs_of_pos hr]; unfold r; linarith))
  have b (x y : Hyperbolic V) : dist x y ≤ D * dist x.coord y.coord :=
    (lower x y).trans (le_mul_of_one_le_left dist_nonneg one_lt_D.le)
  let P : ModelAt V (base : Hyperbolic V) r :=
    ⟨coord,coord_bound hd.le,fun x y _ _ => b x y,
      fun z _ => ⟨⟨z⟩,rfl,b (Hyperbolic.mk z) base⟩⟩
  exact ⟨r,hr,fun x => P.move (motion x) (boost_base _)⟩

end Hyperbolic

/-- Real hyperbolic space of every positive dimension, with sectional
curvature normalized to −1 by its distance formula. -/
theorem hyperbolic (n : ℕ) (hn : 0 < n) :
    FullConclusions (metricVolume n (Hyperbolic (EuclideanSpace ℝ (Fin n)))) Hyperbolic.base := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨r,hr,P⟩ := Hyperbolic.local_model (V:=EuclideanSpace ℝ (Fin n))
  simpa only [finrank_euclideanSpace_fin] using
    model_conclusions Hyperbolic.base Hyperbolic.transitive Hyperbolic.geodesic hr P

end Homogeneous
