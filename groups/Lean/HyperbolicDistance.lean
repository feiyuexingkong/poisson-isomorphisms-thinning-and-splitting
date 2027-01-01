module

public import LorentzSheet
public import Mathlib.Analysis.SpecialFunctions.Arcosh

@[expose] public section

/-!
# The real hyperbolic metric on the positive sheet
-/

open Real Metric Set Function
open scoped Topology RealInnerProductSpace

noncomputable section
namespace Homogeneous

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

namespace Hyperbolic

def delta (x y : Hyperbolic V) := Real.arcosh (pairing x y)

lemma delta_nonneg (x y : Hyperbolic V) : 0 ≤ delta x y :=
  Real.arcosh_nonneg (pairing_ge _ _)

lemma delta_symm (x y : Hyperbolic V) : delta x y = delta y x := by
  rw [delta,delta,pairing_comm]

lemma cosh_delta (x y : Hyperbolic V) : Real.cosh (delta x y) = pairing x y :=
  Real.cosh_arcosh (pairing_ge _ _)

lemma radial (x : Hyperbolic V) : Real.sinh (delta base x) = ‖x.coord‖ := by
  rw [delta,Real.sinh_arcosh (pairing_ge _ _),pairing_base,sq_height,add_sub_cancel_left,
    Real.sqrt_sq (norm_nonneg _)]

lemma delta_boost (a x y : Hyperbolic V) : delta (boost a x) (boost a y) = delta x y := by
  rw [delta,boost_pairing,delta]

lemma base_triangle (x y : Hyperbolic V) : delta x y ≤ delta base x + delta base y := by
  apply (Real.cosh_strictMonoOn.le_iff_le (delta_nonneg _ _)
    (add_nonneg (delta_nonneg _ _) (delta_nonneg _ _))).mp
  rw [cosh_delta,Real.cosh_add,cosh_delta,cosh_delta,pairing_base,pairing_base,
    radial,radial,pairing]
  linarith [(abs_le.mp (abs_real_inner_le_norm x.coord y.coord)).1]

lemma delta_triangle (x y z : Hyperbolic V) : delta x z ≤ delta x y + delta y z := by
  rw [← delta_boost (opposite y) x z,← delta_boost (opposite y) x y,
    ← delta_boost (opposite y) y z,boost_self,delta_symm _ base]
  exact base_triangle _ _

instance : MetricSpace (Hyperbolic V) where
  dist := delta
  dist_self x := by rw [delta,pairing_self,Real.arcosh_zero]
  dist_comm := delta_symm
  dist_triangle := delta_triangle
  eq_of_dist_eq_zero {x y} h :=
    pairing_eq_one _ _ ((Real.arcosh_eq_zero_iff (pairing_ge _ _)).mp h)

instance : MeasurableSpace (Hyperbolic V) := borel _
instance : BorelSpace (Hyperbolic V) := ⟨rfl⟩

theorem cosh_dist (x y : Hyperbolic V) : Real.cosh (dist x y) = pairing x y :=
  cosh_delta _ _

theorem sinh_dist (x : Hyperbolic V) : Real.sinh (dist base x) = ‖x.coord‖ :=
  radial _

theorem cosh_radius (x : Hyperbolic V) : Real.cosh (dist base x) = height x :=
  (cosh_dist _ _).trans (pairing_base _)

def motion (a : Hyperbolic V) : Hyperbolic V ≃ᵢ Hyperbolic V :=
  ⟨⟨boost a,boost (opposite a),inverse_boost a,boost_inverse a⟩,
    Isometry.of_dist_eq (delta_boost a)⟩

lemma transitive (x : Hyperbolic V) : ∃ g : Hyperbolic V ≃ᵢ Hyperbolic V, g base = x :=
  ⟨motion x,boost_base _⟩

/-- A useful exact comparison of the coordinate and hyperbolic distances. -/
lemma distance_identity (x y : Hyperbolic V) :
    dist x.coord y.coord ^ 2 = (2 * Real.sinh (dist x y / 2))^2 + (height x - height y)^2 := by
  rw [dist_eq_norm,norm_sub_sq_real]
  have e := Real.cosh_two_mul (dist x y / 2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),cosh_dist,pairing] at e
  linarith only [e,Real.cosh_sq_sub_sinh_sq (dist x y / 2),sq_height x,sq_height y]

lemma lower (x y : Hyperbolic V) : dist x y ≤ dist x.coord y.coord := by
  apply le_of_sq_le_sq _ dist_nonneg
  rw [distance_identity]
  have le := Real.self_le_sinh_iff.mpr
    (by positivity : 0 ≤ dist x y / 2)
  exact (pow_le_pow_left₀ dist_nonneg (by linarith : dist x y ≤ 2*sinh (dist x y / 2)) 2).trans
    (le_add_of_nonneg_right (sq_nonneg _))

lemma continuous_point : Continuous (Hyperbolic.mk : V → Hyperbolic V) :=
  (LipschitzWith.of_dist_le_mul (K:=1) (fun u v => by
    simpa using lower (Hyperbolic.mk u) (Hyperbolic.mk v))).continuous

end Hyperbolic
end Homogeneous
