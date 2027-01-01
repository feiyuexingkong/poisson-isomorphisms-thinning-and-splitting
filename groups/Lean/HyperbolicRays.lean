module

public import HyperbolicDistance

@[expose] public section

/-!
# Radial geodesics and properness of real hyperbolic space
-/

open Real Metric Set Function
open scoped Topology RealInnerProductSpace

noncomputable section
namespace Homogeneous

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

namespace Hyperbolic

def line (v : V) (t : ℝ) : Hyperbolic V := ⟨Real.sinh t • v⟩

@[simp] lemma line_zero (v : V) : line v 0 = base := by simp [base,line]

lemma line_height {v : V} (hv : ‖v‖ = 1) (t : ℝ) : height (line v t) = Real.cosh t := by
  apply (sq_eq_sq₀ (height_pos _).le (Real.cosh_pos _).le).mp
  rw [sq_height,line,norm_smul,Real.norm_eq_abs,hv,mul_one,sq_abs]
  linarith [Real.cosh_sq_sub_sinh_sq t]

lemma line_dist {v : V} (hv : ‖v‖ = 1) {s t : ℝ} (h : s ≤ t) :
    dist (line v s) (line v t) = t - s := by
  apply Real.cosh_injOn (mem_Ici.mpr dist_nonneg) (mem_Ici.mpr (sub_nonneg.mpr h))
  rw [cosh_dist,pairing,line_height hv,line_height hv,Real.cosh_sub]
  simp only [line,real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,hv]
  ring

lemma unit_direction {x : V} (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

lemma base_geodesic (x : Hyperbolic V) {d : ℝ} (hd : 0 ≤ d) (h : d ≤ dist base x) :
    ∃ z, dist base z = d ∧ dist z x = dist base x - d := by
  by_cases e : x.coord = 0
  · have hx : x = base := Hyperbolic.ext e
    subst x
    rw [dist_self] at h
    exact ⟨base,by rw [dist_self]; linarith,by rw [dist_self]; linarith⟩
  let v := ‖x.coord‖⁻¹ • x.coord
  have hv := unit_direction e
  have eq : line v (dist base x) = x := by
    apply Hyperbolic.ext
    change Real.sinh _ • (‖x.coord‖⁻¹ • x.coord) = x.coord
    rw [sinh_dist,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr e),one_smul]
  refine ⟨line v d,by simpa using line_dist hv hd,?_⟩
  simpa only [eq] using line_dist (v:=v) hv h

theorem geodesic : Geodesic (Hyperbolic V) := by
  intro x y d hd h
  obtain ⟨g,hg⟩ := transitive x
  have he : dist base (g.symm y) = dist x y := by
    rw [← g.dist_eq,g.apply_symm_apply,hg]
  obtain ⟨z,hz,hzy⟩ := base_geodesic (g.symm y) hd (by rwa [he])
  rw [he] at hzy
  refine ⟨g z,by rw [← hg,g.dist_eq,hz],?_⟩
  rw [← g.dist_eq,g.apply_symm_apply] at hzy
  exact hzy

lemma base_compact [FiniteDimensional ℝ V] (r : ℝ) :
    IsCompact (closedBall (base : Hyperbolic V) r) := by
  have := FiniteDimensional.proper ℝ V
  have eq : closedBall (base : Hyperbolic V) r =
      Hyperbolic.mk '' closedBall (0 : V) (sinh r) := by
    ext x
    rw [mem_closedBall,dist_comm,← Real.sinh_le_sinh,sinh_dist]
    constructor
    · intro hx
      exact ⟨x.coord,mem_closedBall.mpr (by rwa [dist_zero_right]),rfl⟩
    rintro ⟨v,hv,rfl⟩
    simpa only [mem_closedBall,dist_zero_right] using hv
  rw [eq]
  exact (isCompact_closedBall _ _).image continuous_point

instance [FiniteDimensional ℝ V] : ProperSpace (Hyperbolic V) where
  isCompact_closedBall x r := by
    obtain ⟨g,hg⟩ := transitive x
    rw [← hg,← g.image_closedBall]
    exact (base_compact r).image g.continuous

instance [Nontrivial V] : NoncompactSpace (Hyperbolic V) where
  noncompact_univ h := by
    obtain ⟨x,hx⟩ := exists_ne (0 : V)
    obtain ⟨R,hR⟩ := h.isBounded.subset_closedBall base
    let t := |R| + 1
    have ht : 0 ≤ t := by unfold t; positivity
    have d := line_dist (unit_direction hx) ht
    rw [line_zero,sub_zero] at d
    have le := mem_closedBall.mp (hR (mem_univ (line (‖x‖⁻¹ • x) t)))
    rw [dist_comm,d] at le
    unfold t at le
    linarith [le_abs_self R]

end Hyperbolic
end Homogeneous
