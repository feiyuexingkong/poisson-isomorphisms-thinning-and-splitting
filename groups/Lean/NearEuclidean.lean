module

public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import GeodesicVolume

@[expose] public section

/-!
# A metric rigidity criterion using uniform almost Euclidean charts
-/

open Metric Set Function
noncomputable section
namespace Homogeneous

variable {M V : Type*} [MetricSpace M] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A single distortion constant suffices, independent of the dimension. -/
def D : ℝ := 1000000000001 / 1000000000000

lemma one_lt_D : 1 < D := by norm_num [D]
lemma D_pos : 0 < D := zero_lt_one.trans one_lt_D

structure ModelAt (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (o : M) (r : ℝ) where
  q : M → V
  upper : ∀ x y : M, dist x o ≤ r → dist y o ≤ r →
    dist (q x) (q y) ≤ D * dist x y
  lower : ∀ x y : M, dist x o ≤ r → dist y o ≤ r →
    dist x y ≤ D * dist (q x) (q y)
  lift : ∀ v : V, dist v (q o) ≤ r → ∃ y, q y = v ∧ dist y o ≤ D * dist v (q o)

namespace ModelAt

variable {o : M} {r : ℝ}

/-- In a Euclidean chart, the far end of a long segment forces the
directions of two successive displacements to be close. -/
private lemma alignment (u v w : V) {d : ℝ} (hd : 0 < d)
    (hu : 999/1000*d ≤ ‖u‖) (hv : ‖v‖ ≤ 21/10*d)
    (hw : 999/1000*d ≤ ‖w‖)
    (ha : ‖(33:ℝ) • u + v‖ ≤ 3201/100*d)
    (hb : 3299/100*d ≤ ‖(33:ℝ) • u + v + w‖) :
    151/100*d ≤ ‖u + w‖ := by
  by_contra! bad
  have eq := norm_add_sq_real ((33:ℝ) • u + v) w
  rw [inner_add_left,real_inner_smul_left] at eq
  have ha' := pow_le_pow_left₀ (norm_nonneg _) ha 2
  have hb' := pow_le_pow_left₀ (by positivity) hb 2
  have hu' := pow_le_pow_left₀ (by positivity) hu 2
  have hw' := pow_le_pow_left₀ (by positivity) hw 2
  have hv' := pow_le_pow_left₀ (norm_nonneg _) hv 2
  have b := pow_le_pow_left₀ (norm_nonneg _) bad.le 2
  rw [norm_add_sq_real] at b
  have c := sq_nonneg ‖v-w‖
  rw [norm_sub_sq_real] at c
  linarith only [ha',hb',hu',hw',hv',eq,b,c,sq_pos_of_pos hd]

/-- A displacement at the chart centre grows by a factor 3/2 either
by squaring the isometry or at a point within 40 displacements. -/
theorem amplify (P : ModelAt V o r) (h : M ≃ᵢ M) {d : ℝ}
    (hd : 0 < d) (dh : dist (h o) o = d) (small : 40*d ≤ r) :
    3/2*d ≤ dist (h (h o)) o ∨ ∃ y, dist y o ≤ 40*d ∧ 3/2*d ≤ dist (h y) y := by
  let u := P.q (h o) - P.q o
  have hc : dist o o ≤ r := by rw [dist_self]; linarith
  have hc' : dist (h o) o ≤ r := by linarith
  have ub := P.upper _ _ hc' hc
  have lb := P.lower _ _ hc' hc
  rw [dist_eq_norm] at ub lb
  change ‖u‖ ≤ D * dist (h o) o at ub
  change dist (h o) o ≤ D * ‖u‖ at lb
  have a : dist (P.q o - (32:ℝ) • u) (P.q o) = 32*‖u‖ := by
    rw [dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul]
    norm_num
  obtain ⟨y,qy,dy⟩ := P.lift (P.q o - (32:ℝ) • u) (by rw [a]; unfold D at *; linarith)
  rw [a] at dy
  have dy' : dist y o ≤ 33*d := by unfold D at *; linarith
  by_cases hy : 3/2*d ≤ dist (h y) y
  · exact Or.inr ⟨y,by linarith,hy⟩
  left
  let v := P.q y - P.q (h y)
  let w := P.q (h (h o)) - P.q (h o)
  have cy : dist y o ≤ r := by linarith
  have chy : dist (h y) o ≤ r := by linarith [dist_triangle (h y) y o]
  have cc : dist (h (h o)) o ≤ r := by
    linarith [dist_triangle (h (h o)) (h o) o,h.dist_eq (h o) o]
  have hv := P.upper _ _ cy chy
  rw [dist_eq_norm,dist_comm y] at hv
  have hw := P.lower _ _ cc hc'
  rw [dist_eq_norm,h.dist_eq] at hw
  have t : P.q (h o) - P.q (h y) = (33:ℝ) • u + v := by
    unfold v
    rw [qy]
    unfold u
    module
  have t' : P.q (h (h o)) - P.q (h y) = (33:ℝ) • u + v + w := by
    rw [← t]
    unfold w
    abel
  have ha := P.upper _ _ hc' chy
  rw [dist_eq_norm,h.dist_eq,dist_comm o,t] at ha
  have hb := P.lower _ _ cc chy
  rw [dist_eq_norm,h.dist_eq,t'] at hb
  have hx := P.upper _ _ hc' cy
  have b : P.q (h o) - P.q y = (33:ℝ) • u := by rw [qy]; unfold u; module
  rw [dist_eq_norm,b,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 33)] at hx
  have hl : 151/100*d ≤ ‖u+w‖ := by
    apply alignment u v w hd
    · unfold D at *; linarith
    · unfold v; unfold D at *; linarith
    · unfold w; unfold D at *; linarith
    · unfold D at *; linarith
    · unfold D at *; linarith
  have fin := P.upper _ _ cc hc
  rw [dist_eq_norm, show P.q (h (h o)) - P.q o = u+w by unfold u w; abel] at fin
  unfold D at *
  linarith


/-- If the inner ball is fixed, Euclidean midpoints bound every
displacement on a larger ball. -/
theorem midpoint (P : ModelAt V o r) (h : M ≃ᵢ M) (hr : 0 < r)
    (hf : ∀ x, dist x o ≤ r/2 → h x = x)
    (y : M) (hy : dist y o ≤ 3*r/4) : dist (h y) y ≤ r/1000 := by
  have ho := hf o (by rw [dist_self]; linarith)
  have eq : dist (h y) o = dist y o := by simpa only [ho] using h.dist_eq y o
  have cy : dist y o ≤ r := by linarith
  have chy : dist (h y) o ≤ r := by linarith
  have hc : dist o o ≤ r := by rw [dist_self]; exact hr.le
  let u := (2⁻¹:ℝ) • (P.q y - P.q o)
  have hu : ‖u‖ = dist (P.q y) (P.q o)/2 := by
    rw [dist_eq_norm]
    unfold u
    rw [norm_smul]
    norm_num
    ring
  have hq := P.upper _ _ cy hc
  have a : dist (P.q o + u) (P.q o) = ‖u‖ := by rw [dist_eq_norm,add_sub_cancel_left]
  obtain ⟨m,qm,dm⟩ := P.lift (P.q o + u) (by rw [a]; unfold D at *; linarith)
  rw [a] at dm
  have hm := hf m (by unfold D at *; linarith)
  let v := P.q (h y) - P.q m
  have hv := P.upper _ _ chy (show dist m o ≤ r by unfold D at *; linarith)
  rw [dist_eq_norm,← hm,h.dist_eq,hm] at hv

  have hmy := P.lower _ _ cy (show dist m o ≤ r by unfold D at *; linarith)
  rw [dist_eq_norm,show P.q y-P.q m = u by rw [qm]; unfold u; module] at hmy
  have hl := P.lower _ _ chy hc
  rw [dist_eq_norm,eq,show P.q (h y)-P.q o = v+u by unfold v; rw [qm]; abel] at hl
  have he := P.lower _ _ chy cy
  rw [dist_eq_norm,show P.q (h y)-P.q y = v-u by unfold v; rw [qm]; unfold u; module] at he
  change ‖v‖ ≤ D * dist y m at hv
  have h1 : ‖v‖ ≤ 50000001/100000000 * dist y o := by
    unfold D at *; linarith [dist_nonneg (x:=y) (y:=o)]
  have h2 : ‖u‖ ≤ 50000001/100000000 * dist y o := by
    unfold D at *; linarith [dist_nonneg (x:=y) (y:=o)]
  have h3 : 99999999/100000000 * dist y o ≤ ‖v+u‖ := by
    unfold D at *; linarith [dist_nonneg (x:=y) (y:=o)]
  have h4 : ‖v-u‖ ≤ 1/1000 * dist y o := by
    by_contra! bad
    have h5 : 0 < dist y o := by
      by_contra! h0
      have hh : y = o := dist_eq_zero.mp (le_antisymm h0 dist_nonneg)
      subst y
      simp [v,u,qm,ho] at bad
    linarith only [pow_le_pow_left₀ (norm_nonneg _) h1 2,
      pow_le_pow_left₀ (norm_nonneg _) h2 2,pow_le_pow_left₀ (by positivity) h3 2,
      pow_le_pow_left₀ (by positivity) bad.le 2,parallelogram_law_with_norm ℝ v u,
      sq_pos_of_pos h5]
  unfold D at *
  linarith

end ModelAt
end Homogeneous
