module

public import InteriorMass
public import FarBounds

@[expose] public section

/-! # Shifted central masses relative to a row atom -/
open MeasureTheory Set Filter Function Real PoissonGroups
open scoped Topology
noncomputable section
namespace FinitePoissonSplitting
namespace Closing


variable {a b : ℝ} {K R M i j : ℕ}

def relative (a : ℝ) (K i j : ℕ) := core a K (i+j) / mass a i
def rise (j : ℕ) := (101/100:ℝ)^j

lemma rise_pos (j : ℕ) : 0 < rise j := by unfold rise; positivity
lemma rise_le (h : i ≤ j) : rise i ≤ rise j :=
  pow_le_pow_right₀ (by norm_num) h

lemma relative_ge (ha : 0 < a) (K i j) : 0 ≤ relative a K i j :=
  div_nonneg (core_ge ha.le _ _) (mass_nonneg ha.le _)
lemma relative_mul (ha : 0 < a) (K i j) :
    relative a K i j * mass a i = core a K (i+j) :=
  div_mul_cancel₀ _ (mass_pos ha _).ne'

namespace TailData
variable (h : TailData a b K R M)
include h

lemma relative_zero (p : (i:ℝ) ≤ 997/1000*a) (q : j ≤ M) :
    relative a K i j = 0 := by
  have l : (j:ℝ) ≤ M := by exact_mod_cast q
  have y : ((i+j:ℕ):ℝ) ≤ 998/1000*a := by push_cast; linarith [h.mhi,h.pa]
  simp [relative,core,ramp_zero h.pa K y]

lemma shift_bound (p : 996/1000*a ≤ (i:ℝ)) (j : ℕ) :
    mass a (i+j) / mass a i ≤ rise j := by
  induction j with
  | zero => simp [rise,(mass_pos h.pa _).ne']
  | succ j ih =>
    have t : mass a (i+j+1) ≤ mass a (i+j) * (101/100) := by
      apply (mul_le_mul_iff_right₀ (show 0 < ((i+j:ℕ):ℝ)+1 by positivity)).mp
      rw [mass_succ]
      have w : a ≤ (((i+j:ℕ):ℝ)+1)*(101/100) := by
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) j,h.pa]
      linarith [mul_le_mul_of_nonneg_right w (mass_nonneg h.pa.le (i+j))]
    rw [← Nat.add_assoc,div_le_iff₀ (mass_pos h.pa _),rise,pow_succ]
    rw [div_le_iff₀ (mass_pos h.pa _),rise] at ih
    linarith

lemma relative_le (i : ℕ) (q : j ≤ M) : relative a K i j ≤ rise j := by
  by_cases e : (i:ℝ) ≤ 997/1000*a
  · rw [h.relative_zero e q]
    exact (rise_pos _).le
  refine le_trans ?_ (h.shift_bound (i := i) (by linarith [h.pa]) j)
  exact div_le_div_of_nonneg_right
    (mul_le_of_le_one_right (mass_nonneg h.pa.le _) (ramp_le ..))
    (mass_nonneg h.pa.le _)

lemma relative_step (i : ℕ) (q : j ≤ M) :
    |relative a K (i+1) j - relative a K i j| ≤ 1/1000 * rise j := by
  by_cases d : (((i+1:ℕ):ℝ)) ≤ 997/1000*a
  · rw [h.relative_zero d q,h.relative_zero (i := i) (by push_cast at d;linarith) q,
      sub_zero,abs_zero]
    exact mul_nonneg (by norm_num) (rise_pos _).le
  have y : (j:ℝ) ≤ M := by exact_mod_cast q
  push_cast at d
  let v := ((i:ℝ)+1)/(((i+j:ℕ):ℝ)+1)
  have r : 9999/10000 - 1/10000 ≤ v := by
    unfold v
    rw [le_div_iff₀ (by positivity)]
    push_cast
    linarith [h.mhi,h.pa]
  have w : v ≤ 1 := by
    unfold v
    rw [div_le_iff₀ (by positivity)]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have g : |ramp a K (i+j+1) * v - ramp a K (i+j)| ≤ 1/1000 := by
    have u := abs_le.mp (h.ramp_change (i+j))
    rw [abs_le]
    constructor <;> linarith [ramp_le a K (i+j+1),
      mul_le_mul_of_nonneg_left r (ramp_ge a K (i+j+1)),
      mul_le_mul_of_nonneg_left w (ramp_ge a K (i+j+1)),u.1,u.2]
  have p := h.pa
  have s := mass_pos p i
  have t := mass_pos p (i+1)
  have k : mass a (i+j+1)/mass a (i+1) = v*(mass a (i+j)/mass a i) := by
    unfold v
    field_simp
    linear_combination mass a i * mass_succ a (i+j) - mass a (i+j) * mass_succ a i
  have e : relative a K (i+1) j - relative a K i j =
      (ramp a K (i+j+1)*v-ramp a K (i+j))*(mass a (i+j)/mass a i) := by
    rw [relative,relative,core,core,Nat.add_right_comm i 1 j]
    rw [mul_comm (mass a (i+j+1)),mul_div_assoc,k]
    ring
  rw [e,abs_mul,abs_of_nonneg (div_pos (mass_pos p _) s).le]
  exact mul_le_mul g (h.shift_bound (i := i) (by linarith [h.large]) j)
    (div_pos (mass_pos p _) s).le (by norm_num)

end TailData

end Closing
end FinitePoissonSplitting
