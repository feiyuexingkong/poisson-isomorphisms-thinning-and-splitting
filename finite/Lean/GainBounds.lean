module

public import CrossRate

@[expose] public section

/-! # Uniform one-step and central estimates on the crossing rate -/
open MeasureTheory Set Filter Function Real PoissonGroups
open scoped Topology
noncomputable section
namespace FinitePoissonSplitting
namespace Closing


variable {a b : ℝ} {K i : ℕ}

namespace Band
variable (h : Band a b K)
include h

lemma gain_step (hi : i ≤ K+2) :
    0 ≤ gain a b (i+1)-gain a b i ∧ gain a b (i+1)-gain a b i ≤ 9/10/a := by
  let f x := gain a x (i+1)-gain a x i
  let g x := x/a * (mass (a+x) i / mass a i)
  have d (x) : HasDerivAt f (g x) x := by
    unfold g
    rw [← mass_div_step h.pa]
    exact (gain_deriv a x (i+1)).sub (gain_deriv a x i)
  have z : f 0 = 0 := by simp [f,gain,flow]
  have p := h.pa
  have r : f 0 ≤ f b := by
    apply compare_values h.pb.le (fun x _ => d x)
    intro x hx
    exact mul_nonneg (div_pos hx.1 p).le
      (div_pos (mass_pos (add_pos p hx.1) i) (mass_pos p i)).le
  let q x := (x^2/2*(10001/10000)/a)-f x
  have t : q 0 ≤ q b := by
    apply compare_values (g := fun x => x/a*(10001/10000) - g x) h.pb.le
    · intro x _
      have w := ((((hasDerivAt_id' x).pow 2).div_const 2).mul_const (10001/10000)).div_const a
      convert w.sub (d x) using 1
      ring
    · intro x hx
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (h.nearby hi hx) (div_pos hx.1 p).le)
  have m : b^2/2*(10001/10000)/a ≤ 9/10/a :=
    div_le_div_of_nonneg_right (by nlinarith [h.pb,h.high]) p.le
  unfold q at t
  rw [z] at r t
  norm_num at t
  change 0 ≤ f b ∧ f b ≤ _
  constructor <;> linarith

lemma gain_box (hi : i ≤ K+2) :
    72/100 ≤ gain a b i ∧ gain a b i ≤ 73/100 + 9/10*((i:ℝ)/a) := by
  induction i with
  | zero =>
    rw [gain_zero]
    norm_num
    constructor <;> linarith [h.zero_bounds.1,h.zero_bounds.2]
  | succ i e =>
    have z : i ≤ K+2 := by omega
    obtain ⟨u,v⟩ := e z
    obtain ⟨p,q⟩ := h.gain_step z
    rw [Nat.cast_succ,add_div]
    rw [show (9:ℝ)/10/a=(9/10)*(1/a) by ring] at q
    constructor <;> linarith

lemma gain_central (hi : 997/1000*a ≤ (i:ℝ)) : 1285/1000 ≤ gain a b i := by
  have p := h.pa
  have r := h.pb
  have z := tail_secant p r i
  have f : 996/1000 ≤ (i:ℝ)*secant a b := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (secant_lower p r) (Nat.cast_nonneg _))
    rw [mul_one_div,le_div_iff₀ (by positivity)]
    linarith [h.large,h.high]
  have w : 1285/1000 ≤ b+b^2/2*(i*secant a b-1) := by
    have e := mul_le_mul_of_nonneg_left f (sq_nonneg b)
    nlinarith [h.low,h.high]
  exact (le_div_iff₀ (mass_pos p i)).mpr
    ((mul_le_mul_of_nonneg_right w (mass_nonneg p.le _)).trans z)

lemma gain_last (hi : K ≤ i+10) : 1288/1000 ≤ gain a b i := by
  have p := h.pa
  have r := h.pb
  have z := tail_secant p r i
  have f : 999/1000 ≤ (i:ℝ)*secant a b := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (secant_lower p r) (Nat.cast_nonneg _))
    rw [mul_one_div,le_div_iff₀ (by positivity)]
    have y : (K:ℝ) ≤ i+10 := by exact_mod_cast hi
    linarith [h.large,h.high,h.key.1]
  have w : 1288/1000 ≤ b+b^2/2*(i*secant a b-1) := by
    have e := mul_le_mul_of_nonneg_left f (sq_nonneg b)
    nlinarith [h.low,h.high]
  exact (le_div_iff₀ (mass_pos p i)).mpr
    ((mul_le_mul_of_nonneg_right w (mass_nonneg p.le _)).trans z)

end Band

end Closing
end FinitePoissonSplitting
