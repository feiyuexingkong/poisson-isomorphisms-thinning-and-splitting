module

public import UpperBlocks

@[expose] public section

/-!
# Explicit finite bounds for the proportions of feasible and merged intervals
-/
open MeasureTheory Set Filter IIDCloud
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Tori.Circles
open Counts TV Bands

variable {m k : ℕ} {a b : ℝ}

open Real Large

def leftFactor (m : ℕ) (a : ℝ) := (1 - (m:ℝ)⁻¹) * (1-a)
def rightFactor (m : ℕ) (a : ℝ) := (1+a+2*(m:ℝ)⁻¹)*(1+a)/(1-2*a)
def initial (m : ℕ) (a : ℝ) := Icc 0 (back m a ((m / 2 : ℕ) : ℝ))

namespace Regime
variable (r : Regime m a)
include r

lemma cost_bounds :
    cost m a / U a ∈ Icc (2*(1-a)/m) (2*(1+a)/m) := by
  have p := card_pos r.card
  have q := U_pos r.pos
  have v := r.pos
  have t := sub_nonneg.mpr r.unit
  have e : cost m a = exp (-a) * a^2 / (m:ℝ) := by
    rw [cost,orbit]; field_simp
  rw [e,div_right_comm]
  refine ⟨div_le_div_of_nonneg_right ((le_div_iff₀ q).mpr ?_) p.le,
    div_le_div_of_nonneg_right ((div_le_iff₀ q).mpr ?_) p.le⟩
  · linarith only [mul_le_mul_of_nonneg_left (U_upper v.le) t,
      mul_le_mul_of_nonneg_right (add_one_le_exp (-a)) (sq_nonneg a)]
  · have h := (div_le_iff₀ (by positivity : 0 < 2*(1+a))).mp (U_lower v.le)
    linarith only [h,mul_le_of_le_one_left (sq_nonneg a) (exp_le_one_iff.mpr (neg_nonpos.mpr v.le))]

lemma left_bound : leftFactor m a ≤ ((m/2:ℕ):ℝ) * (cost m a / U a) := by
  have p := card_pos r.card
  have l : (m:ℝ) ≤ 2*(((m/2:ℕ):ℝ))+1 := by
    exact_mod_cast (show m ≤ 2 * (m / 2) + 1 by omega)
  calc
    leftFactor m a = ((m:ℝ)-1)/2 * (2*(1-a)/m) := by
      unfold leftFactor
      field_simp
    _ ≤ ((m/2:ℕ):ℝ) * (2*(1-a)/m) :=
      mul_le_mul_of_nonneg_right (by linarith only [l])
        (div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr r.unit)) p.le)
    _ ≤ _ := mul_le_mul_of_nonneg_left r.cost_bounds.1 (by positivity)

lemma right_bound :
    (endpoint m a + 1) * (cost m a / U a) / (1-2*a) ≤ rightFactor m a := by
  have p := card_pos r.card
  have v := r.pos
  refine le_trans (div_le_div_of_nonneg_right
    (mul_le_mul (add_le_add_left r.top_bounds.2 1) r.cost_bounds.2
      (div_nonneg r.cost_pos.le (U_nonneg v.le)) (by positivity)) r.strict.le) ?_
  unfold rightFactor
  apply le_of_eq
  field_simp

lemma sandwich : proportion m a ∈
    Icc (leftFactor m a * min 1 (innerWidth m a)) (rightFactor m a * min 1 (outerWidth m a)) := by
  have q := U_pos r.pos
  have p := r.pos
  have e : 0 ≤ min 1 (innerWidth m a) := by unfold innerWidth; positivity
  have t : 0 ≤ min 1 (outerWidth m a) := by
    have d := tail_nonneg (pois_law p.le) 3
    have u := r.cost_pos
    change 0 ≤ min 1 (1/2 + _ / cost m a)
    positivity
  unfold proportion
  constructor
  · refine (mul_le_mul_of_nonneg_right r.left_bound e).trans
      (le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right r.lower_menu q.le))
    ring
  · refine (div_le_div_of_nonneg_right r.upper_menu q.le).trans
      (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right r.right_bound t))
    ring

lemma upper_one : proportion m a ≤ 1 := by
  rw [proportion,div_le_one (U_pos r.pos)]
  have e := measureReal_mono (μ := volume) r.menu_subset (by rw [Real.volume_Icc]; finiteness)
  rwa [volume_real_Icc_of_le r.regular_endpoint.1,sub_zero] at e

lemma initial_length (h : 1 ≤ innerWidth m a) :
    initial m a ⊆ menu m a ∧ volume.real (initial m a) / U a ∈ Icc (leftFactor m a) 1 := by
  have v := r.back_spec (show ((m / 2 : ℕ) : ℝ) ∈ Icc 0 (endpoint m a)
    from ⟨by positivity,r.half_le⟩)
  have e := r.length_bounds (s := 0) le_rfl r.half_le (by positivity)
  have p := (r.back_spec ⟨le_rfl,r.endpoint_nonneg⟩).1.1
  have q := U_pos r.pos
  refine ⟨r.merged h,?_,(div_le_div_of_nonneg_right
    (measureReal_mono (r.merged h) r.menu_finite) q.le).trans r.upper_one⟩
  rw [initial,volume_real_Icc_of_le v.1.1,sub_zero]
  refine r.left_bound.trans ?_
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith only [p,e.1]) q.le

end Regime

end Tori.Circles
end EquivariantThinning
