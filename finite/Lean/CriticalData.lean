module

public import ResidualInput
public import TrialPrices

@[expose] public section

/-! # Explicit margins for the critical band -/
open MeasureTheory Set Filter Function Real PoissonGroups
open scoped Topology
noncomputable section
namespace FinitePoissonSplitting
namespace Closing


structure Band (a b : ℝ) (K : ℕ) : Prop where
  large : 10^60 ≤ a
  low : 1289/1000 ≤ b
  high : b ≤ 129/100
  cutoff_eq : K = cutoff a b

structure TailData (a b : ℝ) (K R M : ℕ) : Prop extends Band a b K where
  rlo : 40*a ≤ (R:ℝ)
  rhi : (R:ℝ) ≤ 41*a
  mlo : 10000000 ≤ M
  mhi : (M:ℝ) ≤ a/10000
  fits : ReserveFits a b R M
  budget : exp (-(300*a)) ≤ mass b M

variable {a b : ℝ} {K R M i : ℕ}

namespace Band
variable (h : Band a b K)
include h

lemma pa : 0 < a := by linarith [h.large]
lemma pb : 0 < b := by linarith [h.low]
lemma plo : 5/4 < b := by linarith [h.low]
lemma key : a < (K:ℝ)+1 ∧ (K:ℝ) ≤ a+b := h.cutoff_eq.symm ▸ cutoff_bounds h.pa h.pb
lemma Klo : 1000 ≤ K := by
  have y : (1000:ℝ) ≤ K := by linarith [h.key.1,h.large]
  exact_mod_cast y

lemma zero_bounds : 27/100 ≤ exp (-b) ∧ exp (-b) ≤ 28/100 := by
  have l : 19/10 < exp (1289/2000) := by
    have w := (abs_le.mp (exp_bound (x := 1289/2000) (by norm_num)
      (show 0 < 8 by norm_num))).1
    norm_num [Finset.sum_range_succ,Nat.factorial] at w
    linarith
  have u : exp (129/200) < 191/100 := by
    have w := exp_bound' (x := 129/200) (by norm_num) (by norm_num) (show 0 < 8 by norm_num)
    norm_num [Finset.sum_range_succ,Nat.factorial] at w
    linarith
  have d := exp_le_exp.mpr h.low
  have e := exp_le_exp.mpr h.high
  rw [show (1289:ℝ)/1000 = 1289/2000+1289/2000 by norm_num,exp_add] at d
  rw [show (129:ℝ)/100 = 129/200+129/200 by norm_num,exp_add] at e
  rw [exp_neg,inv_eq_one_div,le_div_iff₀ (exp_pos _),div_le_iff₀ (exp_pos _)]
  constructor <;> nlinarith [exp_pos (129/200)]

lemma mass_bounds (i : ℕ) :
    27/100 * expTerm (1289/1000) i ≤ mass b i ∧
    mass b i ≤ 28/100 * expTerm (129/100) i := by
  rw [mass_eq]
  exact ⟨mul_le_mul h.zero_bounds.1 (Completion.expTerm_mono (by norm_num) h.low _)
      (expTerm_nonneg (by norm_num) _) (exp_pos _).le,
    mul_le_mul h.zero_bounds.2 (Completion.expTerm_mono h.pb.le h.high _)
      (expTerm_nonneg h.pb.le _) (by norm_num)⟩

lemma third : 96/1000 ≤ mass b 3 ∧ mass b 3 ≤ 101/1000 := by
  have m := h.mass_bounds 3
  norm_num [expTerm,Nat.factorial] at m
  constructor <;> linarith

lemma fourth : mass b 4 ≤ 33/1000 := by
  have m := (h.mass_bounds 4).2
  norm_num [expTerm,Nat.factorial] at m
  linarith

end Band

namespace TailData
variable (h : TailData a b K R M)
include h

lemma Klt : K+100 < R := by
  have e : (K:ℝ)+100 < R := by linarith [h.key.2,h.high,h.large,h.rlo]
  exact_mod_cast e

lemma Mthree : 3 ≤ M := by linarith [h.mlo]

end TailData

end Closing
end FinitePoissonSplitting
