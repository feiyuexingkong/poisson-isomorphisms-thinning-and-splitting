module

public import FamilyKernel

@[expose] public section

/-!
# Summing the multiscale covering errors

For an observation of volume V, the survival probability at level k
is A^(-k). The mesh at offset j = k - level has cost B^j and
the exponent in its void probability grows by the same factor.
The resulting window tail has order 1/V without a logarithm.
-/
open MeasureTheory Set Filter Function
noncomputable section
namespace UniversalPoisson.Radius

theorem power_sum {a : ℝ} (ha : 2 ≤ a) (n : ℕ) :
    ∑ i ∈ Finset.range (n+1), a^i ≤ 2 * a^n := by
  have ha0 : 0 < a := by linarith
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right ha (pow_pos ha0 n).le]

theorem inverse_sum {a : ℝ} (ha : 2 ≤ a) (n : ℕ) :
    ∑ i ∈ Finset.range n, (a^i)⁻¹ ≤ 2 := by
  have ha0 : 0 < a := by linarith
  simp_rw [← inv_pow]
  have hi : a⁻¹ ≤ 1/2 := by rw [inv_eq_one_div]; gcongr
  have h : 0 < 1 - a⁻¹ := by linarith
  apply le_of_mul_le_mul_right _ h
  nlinarith [geom_sum_mul a⁻¹ n, pow_pos (inv_pos.mpr ha0) n]

def mesh (B u : ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k+1), B^j * Real.exp (-(u * B^j))

theorem mesh_bound {B u : ℝ} (hb : 2 ≤ B) (hu : 0 < u) (k : ℕ) :
    mesh B u k ≤ 4 / u^2 := by
  have hb0 : 0 < B := by linarith
  refine le_trans (b := ∑ j ∈ Finset.range (k+1), 2 / u^2 * (B^j)⁻¹) ?_ ?_
  · apply Finset.sum_le_sum
    intro j _
    have h := Real.pow_div_factorial_le_exp (u * B^j) (by positivity) 2
    norm_num [Nat.factorial] at h
    rw [Real.exp_neg,← div_eq_mul_inv]
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    field_simp
    rw [mul_comm u (B^j)] at h
    nlinarith
  · rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (inverse_sum hb (k+1)) (by positivity : 0 ≤ 2/u^2)).trans ?_
    exact le_of_eq (by ring)

theorem scale_mixture {A B c V : ℝ} (ha : 2 ≤ A) (hb : 2 ≤ B)
    (hc : 0 < c) (hv : 0 < V) (K : ℕ) (hlo : A^K ≤ V) (hhi : V ≤ A^(K+1)) :
    (A^(K+1))⁻¹ +
      (∑ k ∈ Finset.range (K+1), (A^k)⁻¹ * mesh B (c * V / A^k) k) ≤
          (1 + 8/c^2) / V := by
  have ha0 : 0 < A := by linarith
  have hh : (A^(K+1))⁻¹ ≤ 1/V := by rw [inv_eq_one_div]; gcongr
  rw [add_div]
  refine add_le_add hh ?_
  refine le_trans (b := ∑ k ∈ Finset.range (K+1), 4 / (c*V)^2 * A^k) ?_ ?_
  · apply Finset.sum_le_sum
    intro k _
    refine (mul_le_mul_of_nonneg_left (mesh_bound hb (by positivity : 0 < c * V / A^k) k)
      (by positivity : 0 ≤ (A^k)⁻¹)).trans ?_
    exact le_of_eq (by field_simp)
  · rw [← Finset.mul_sum]
    have h : ∑ i ∈ Finset.range (K+1), A^i ≤ 2 * V :=
      (power_sum ha K).trans (by gcongr)
    refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 4/(c*V)^2)).trans ?_
    exact le_of_eq (by field_simp; ring)

end UniversalPoisson.Radius
