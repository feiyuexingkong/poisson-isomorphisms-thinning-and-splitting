module

public import NearEuclidean

@[expose] public section

/-!
# The positive Lorentz hyperboloid and its boosts
-/

open Real Metric Set Function
open scoped Topology RealInnerProductSpace

noncomputable section
namespace Homogeneous

variable {V : Type*} [NormedAddCommGroup V]

/-- Spatial coordinates on the upper sheet of the unit hyperboloid.
The time coordinate is determined by the Lorentz norm condition. -/
@[ext] structure Hyperbolic (V : Type*) where
  coord : V

namespace Hyperbolic

def base : Hyperbolic V := ⟨0⟩

def height (x : Hyperbolic V) := √(1 + ‖x.coord‖^2)

lemma sq_height (x : Hyperbolic V) : height x ^ 2 = 1 + ‖x.coord‖^2 :=
  Real.sq_sqrt (by positivity)

lemma height_pos (x : Hyperbolic V) : 0 < height x := by unfold height; positivity

lemma height_ge (x : Hyperbolic V) : 1 ≤ height x := by
  nlinarith [sq_height x,height_pos x,sq_nonneg ‖x.coord‖]

lemma height_gt (x : Hyperbolic V) : ‖x.coord‖ < height x := by
  nlinarith [sq_height x,height_pos x,norm_nonneg x.coord]

@[simp] lemma height_base : height (base : Hyperbolic V) = 1 := by simp [height,base]

def opposite (a : Hyperbolic V) : Hyperbolic V := ⟨-a.coord⟩

@[simp] lemma opposite_opposite (a : Hyperbolic V) : opposite (opposite a) = a := by
  ext
  simp [opposite]

@[simp] lemma height_opposite (a : Hyperbolic V) : height (opposite a) = height a := by
  simp [height,opposite]

variable [InnerProductSpace ℝ V]

def pairing (x y : Hyperbolic V) := height x * height y - ⟪x.coord,y.coord⟫

@[simp] lemma pairing_base (x : Hyperbolic V) : pairing base x = height x := by
  rw [pairing,height_base]
  simp [base]

lemma pairing_comm (x y : Hyperbolic V) : pairing x y = pairing y x := by
  rw [pairing,pairing,mul_comm,real_inner_comm]

@[simp] lemma pairing_self (x : Hyperbolic V) : pairing x x = 1 := by
  rw [pairing,← pow_two,sq_height,real_inner_self_eq_norm_sq,add_sub_cancel_right]

def shift (a x : Hyperbolic V) :=
  height x + ⟪a.coord,x.coord⟫ / (1 + height a)

def boost (a x : Hyperbolic V) : Hyperbolic V :=
  ⟨x.coord + shift a x • a.coord⟩

@[simp] lemma boost_base (a : Hyperbolic V) : boost a base = a := by
  ext
  simp [boost,shift,base,height]

private lemma preserve (a x y : Hyperbolic V) :
    (height a * height x + ⟪a.coord,x.coord⟫) *
      (height a * height y + ⟪a.coord,y.coord⟫) -
      ⟪(boost a x).coord,(boost a y).coord⟫ = pairing x y := by
  have hh : 0 < 1 + height a := by linarith [height_pos a]
  have sq : ‖a.coord‖^2 = height a ^ 2 - 1 := by linarith [sq_height a]
  simp only [pairing,boost,shift,inner_add_left,inner_add_right,
    real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,
    real_inner_comm a.coord x.coord,sq]
  field_simp
  ring

lemma boost_height (a x : Hyperbolic V) :
    height (boost a x) = height a * height x + ⟪a.coord,x.coord⟫ := by
  have h₁ := preserve a x x
  rw [pairing_self,real_inner_self_eq_norm_sq,← pow_two] at h₁
  have h₂ : 0 < height a * height x + ⟪a.coord,x.coord⟫ := by
    have b := (abs_le.mp (abs_real_inner_le_norm a.coord x.coord)).1
    have c := (mul_le_mul_of_nonneg_right (height_gt a).le (norm_nonneg x.coord)).trans_lt
      (mul_lt_mul_of_pos_left (height_gt x) (height_pos a))
    linarith
  apply (sq_eq_sq₀ (height_pos _).le h₂.le).mp
  rw [sq_height]
  linarith

lemma boost_pairing (a x y : Hyperbolic V) :
    pairing (boost a x) (boost a y) = pairing x y := by
  rw [pairing,boost_height,boost_height]
  exact preserve a x y

@[simp] lemma inverse_boost (a x : Hyperbolic V) : boost (opposite a) (boost a x) = x := by
  have eq : shift (opposite a) (boost a x) = shift a x := by
    have hh : 0 < 1 + height a := by linarith [height_pos a]
    have sq : ‖a.coord‖^2 = height a ^ 2 - 1 := by linarith [sq_height a]
    rw [shift,height_opposite,boost_height]
    simp only [opposite,boost,inner_neg_left,inner_add_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,sq,shift]
    field_simp
    ring
  ext
  change x.coord + shift a x • a.coord + shift (opposite a) (boost a x) • -a.coord = _
  rw [eq,smul_neg,add_neg_cancel_right]

@[simp] lemma boost_inverse (a x : Hyperbolic V) : boost a (boost (opposite a) x) = x := by
  simpa only [opposite_opposite] using inverse_boost (opposite a) x

@[simp] lemma boost_self (a : Hyperbolic V) : boost (opposite a) a = base := by
  simpa only [boost_base] using inverse_boost a base

lemma pairing_ge (x y : Hyperbolic V) : 1 ≤ pairing x y := by
  rw [← boost_pairing (opposite x),boost_self,pairing_base]
  exact height_ge _

lemma pairing_eq_one (x y : Hyperbolic V) (h : pairing x y = 1) : x = y := by
  rw [← boost_pairing (opposite x),boost_self,pairing_base] at h
  have p : boost (opposite x) y = base := by
    ext
    apply norm_eq_zero.mp
    have e := sq_height (boost (opposite x) y)
    rw [h] at e
    nlinarith
  simpa only [boost_inverse,boost_base] using (congrArg (boost x) p).symm

end Hyperbolic
end Homogeneous
