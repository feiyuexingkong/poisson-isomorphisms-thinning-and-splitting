module

public import CentralWindow
public import FarGap

@[expose] public section

/-!
# Sawtooth term at the lattice boundary

The expansion is uniform up to b = 1.3 for the exact test V.
For D the larger range b ≤ 3 is allowed.
-/
open Real
noncomputable section
namespace FinitePoissonSplitting

variable {a b : ℝ}

def kappa (a b : ℝ) := b / log (1+b/a)
def phase (a b : ℝ) := kappa a b - (cutoff a b : ℝ)
def saw (a b : ℝ) := (7-2*b)/3 - (2-b)*phase a b

theorem kappa_pos (ha : 0 < a) (hb : 0 < b) : 0 < kappa a b :=
  div_pos hb (log_pos (by linarith [div_pos hb ha]))

theorem phase_range (ha : 0 < a) (hb : 0 < b) :
    0 ≤ phase a b ∧ phase a b < 1 := by
  exact ⟨sub_nonneg.mpr (Nat.floor_le (kappa_pos ha hb).le),
    sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one (kappa a b))⟩

theorem kappa_bounds (ha : 0 < a) (hb : 0 < b) :
    0 ≤ a+b/2 - kappa a b ∧ a+b/2 - kappa a b ≤ b^2/(4*a+2*b) := by
  have pr : 1 < 1+b/a := by linarith [div_pos hb ha]
  have h := log_tangent_lower pr.le
  have u := log_tangent_upper pr.le
  have p := log_pos pr
  have l : kappa a b ≤ a+b/2 := by
    apply (div_le_iff₀ p).mpr
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity))
    field_simp
    nlinarith
  have r : 2*a*(a+b)/(2*a+b) ≤ kappa a b := by
    apply (le_div_iff₀ p).mpr
    have v := mul_le_mul_of_nonneg_left u (show 0 ≤ 2*a*(a+b)/(2*a+b) by positivity)
    rw [show 1+b/a-(1+b/a)⁻¹ = ((2*a+b)/(a*(a+b)))*b by field_simp; ring,
      ← mul_assoc (2*a*(a+b)/(2*a+b)) ((2*a+b)/(a*(a+b))),
      show 2*a*(a+b)/(2*a+b)*((2*a+b)/(a*(a+b))) = 2 by field_simp] at v
    linarith
  refine ⟨sub_nonneg.mpr l,?_⟩
  have e : a+b/2 - 2*a*(a+b)/(2*a+b) = b^2/(4*a+2*b) := by field_simp; ring
  linarith

theorem saw_bounds (ha : 0 < a) (hb : 0 < b) (hu : b ≤ 3) :
    |saw a b| ≤ 5 := by
  obtain ⟨p,q⟩ := phase_range ha hb
  unfold saw
  rw [abs_le]
  constructor <;> nlinarith

theorem D_saw (ha : 10 ≤ a) (hb : 0 < b) (hu : b ≤ 3) :
    |D a b - (thresholdFn b + saw a b * centerMass (cutoff a b))| ≤
      1592 * unitError (cutoff a b) := by
  let k := cutoff a b
  have pa : 0 < a := by linarith
  have t : a < (k:ℝ)+1 ∧ (k:ℝ) ≤ a+b := cutoff_bounds pa hb
  have pk : 0 < (k:ℝ) := by linarith
  have h := kappa_bounds pa hb
  have s : |a+b/2 - kappa a b| ≤ 9/(2*k) := by
    rw [abs_of_nonneg h.1]
    exact h.2.trans (div_le_div₀ (by norm_num) (by nlinarith) (by positivity) (by linarith))
  have m : |(b-2)*(a+b/2-kappa a b)*centerMass k| ≤ 9 * unitError k := by
    rw [abs_mul, abs_mul, abs_of_pos (centerMass_pos pk)]
    have v := mul_le_mul (show |b-2| ≤ 2 from abs_le.mpr ⟨by linarith,by linarith⟩)
      s (abs_nonneg _) (by norm_num)
    refine (mul_le_mul_of_nonneg_right v (centerMass_pos pk).le).trans (le_of_eq ?_)
    unfold unitError
    ring
  have c := D_center ha hb hu
  dsimp only at c
  rw [abs_le] at m c ⊢
  unfold saw phase
  unfold k at m
  constructor <;> linarith

theorem V_saw (ha : 100000000 ≤ a) (hb : 0 < b) (hu : b ≤ 13/10) :
    |V a b - (thresholdFn b + saw a b * centerMass (cutoff a b))| ≤
      1592 * unitError (cutoff a b) + exp (-(a/4000)) := by
  have v := V_gap ha hb hu
  have d := D_saw (a := a) (by linarith) hb (by linarith)
  rw [abs_le] at d ⊢
  constructor <;> linarith [exp_pos (-(a/4000))]

end FinitePoissonSplitting
