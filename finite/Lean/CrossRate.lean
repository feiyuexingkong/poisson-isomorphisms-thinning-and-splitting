module

public import CriticalData

@[expose] public section

/-! # The crossing rate and its discrete derivative -/
open MeasureTheory Set Filter Function Real PoissonGroups
open scoped Topology
noncomputable section
namespace FinitePoissonSplitting
namespace Closing


def flow (a b : ℝ) (i : ℕ) :=
  poissonTail (a+b) (i+1) - poissonTail a (i+1)
def gain (a b : ℝ) (i : ℕ) := flow a b i / mass a i

variable {a b x : ℝ} {K i : ℕ}

lemma flow_step (a b : ℝ) (i : ℕ) :
    flow a b i - flow a b (i+1) = mass (a+b) (i+1) - mass a (i+1) := by
  unfold flow
  linarith [poissonTail_succ (a+b) (i+1),poissonTail_succ a (i+1)]

lemma flow_zero (a b : ℝ) : flow a b 0 = mass a 0 - mass (a+b) 0 := by
  have e := poissonTail_succ (a+b) 0
  have f := poissonTail_succ a 0
  rw [poissonTail_zero] at e f
  unfold flow
  linarith

lemma gain_eq (ha : 0 < a) (b : ℝ) (i : ℕ) : gain a b i * mass a i = flow a b i :=
  div_mul_cancel₀ _ (mass_pos ha _).ne'

lemma gain_zero (a b : ℝ) : gain a b 0 = 1-exp (-b) := by
  rw [gain,flow_zero,mass_eq,mass_eq,expTerm_zero,expTerm_zero,neg_add,exp_add]
  field_simp

lemma gain_deriv (a x : ℝ) (i : ℕ) :
    HasDerivAt (fun u => gain a u i) (mass (a+x) i / mass a i) x := by
  have h := (poissonTail_deriv (a+x) i).comp x
    ((hasDerivAt_const x a).add (hasDerivAt_id' x))
  simpa only [gain,flow,zero_add,mul_one,Function.comp_apply,Function.comp_def] using
    ((h.sub_const (poissonTail a (i+1))).div_const (mass a i))

lemma mass_div_step (ha : 0 < a) (x : ℝ) (i : ℕ) :
    mass (a+x) (i+1) / mass a (i+1) - mass (a+x) i / mass a i =
    x / a * (mass (a+x) i / mass a i) := by
  have q := mass_pos ha i
  have p := mass_pos ha (i+1)
  field_simp
  have t : mass (a+x) (i+1) * (a*mass a i) =
      (a+x)*mass (a+x) i * mass a (i+1) := by
    rw [← mass_succ a i,← mass_succ (a+x) i]
    ring
  linarith

namespace Band
variable (h : Band a b K)
include h

lemma nearby (hi : i ≤ K+2) (hx : x ∈ Ioo 0 b) :
    mass (a+x) i / mass a i ≤ 10001/10000 := by
  have p := h.pa
  have e : i * log (1+x/a) - x ≤ 1/100000 := by
    have y := log_le_sub_one_of_pos (show 0 < 1+x/a by linarith [div_pos hx.1 p])
    rw [add_sub_cancel_left] at y
    have w := mul_le_mul_of_nonneg_left y (Nat.cast_nonneg (α := ℝ) i)
    rw [← mul_div_assoc] at w
    have r : (i:ℝ) ≤ K+2 := by exact_mod_cast hi
    have v : (i:ℝ)*x/a ≤ x+1/100000 := (div_le_iff₀ p).mpr (by
      nlinarith [mul_le_mul_of_nonneg_right (show (i:ℝ) ≤ a+4 by linarith [h.key.2,h.high]) hx.1.le,
        h.large,h.high,hx.2])
    linarith
  rw [mass_ratio p hx.1.le, mul_div_cancel_right₀ _ (mass_pos p i).ne']
  refine (exp_le_exp.mpr e).trans ?_
  have r := exp_bound_div_one_sub_of_interval (x := 1/100000) (by norm_num) (by norm_num)
  norm_num at r
  linarith

lemma gain_upper (hi : i ≤ K+2) : gain a b i ≤ 1291/1000 := by
  obtain ⟨x,hx,e⟩ := exists_hasDerivAt_eq_slope (fun u => gain a u i)
    (fun u => mass (a+u) i / mass a i) h.pb
    (fun u _ => (gain_deriv a u i).continuousAt.continuousWithinAt) (fun u _ => gain_deriv a u i)
  have w : gain a 0 i = 0 := by simp [gain,flow]
  rw [sub_zero,w,sub_zero] at e
  have y := h.nearby hi hx
  rw [e,div_le_iff₀ h.pb] at y
  linarith [h.high]

end Band

end Closing
end FinitePoissonSplitting
