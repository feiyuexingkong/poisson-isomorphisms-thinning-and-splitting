module

public import RatioGap

@[expose] public section

/-! # Simultaneous endpoint prices in the off-critical table -/
open MeasureTheory Set Filter Function Real PoissonGroups
open scoped Topology
noncomputable section
namespace FinitePoissonSplitting
namespace Completion


open Roles

variable {a b t ε : ℝ} {s : ℕ → ℝ} {i : ℕ}

lemma Profile.retention (p : Profile a ε s) (d : Distance t b ε)
    (ha : 0 < a) (hi : a/4 ≤ i) (hj : 2 ≤ i) :
    away a b t s i 0 / expTerm (a+b) i ≤ 99/100 := by
  have hb : 0 < b := by linarith [d.lower]
  have c := expTerm_pos ha i
  have e : 1 + s i ≤ 99/100 * ((1+b/a)^i) := by
    have w := one_add_mul_le_pow (a := b/a) (show -2 ≤ b/a by linarith [div_pos hb ha]) i
    refine le_trans ?_ (mul_le_mul_of_nonneg_left w (by norm_num))
    have f := (le_div_iff₀ ha).mp (p.growth i)
    rw [← mul_div_assoc,mul_add,mul_one,← mul_div_assoc]
    have u := mul_lt_mul_of_pos_right d.lower (show 0 < (i:ℝ) by linarith)
    have v := mul_le_mul_of_nonneg_right d.small (Nat.cast_nonneg (α := ℝ) i)
    have r : 1+s i-99/100 ≤ 99/100*((i:ℝ)*b)/a :=
      (le_div_iff₀ ha).mpr (by linarith)
    linarith
  have k : expTerm (a+b) i = (1+b/a)^i * expTerm a i := by
    rw [show 1+b/a=(a+b)/a by field_simp,expTerm,expTerm,div_pow]
    field_simp
  apply (div_le_iff₀ (expTerm_pos (add_pos ha hb) i)).mpr
  rw [k]
  exact (away_row hb hj).trans (by linarith [mul_le_mul_of_nonneg_right e c.le])

lemma Profile.row_price (p : Profile a ε s) (d : Distance t b ε)
    (ha : 100000000 ≤ a) (hi : 0 < i) (hr : 0 < away a b t s i 0) :
    expTerm (a+b) i ≤ target a b i ∧
    Roles.price i (expTerm (a+b) i) (target a b i) (away a b t s i 0) ≤ 1-1/(4*a) := by
  have pa : 0 < a := by linarith
  have pb : 0 < b := by linarith [d.lower]
  have w := expTerm_pos (add_pos pa pb) i
  have h : 1/(4*a) ≤ 1/100 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  by_cases l : (i:ℝ) ≤ a/4
  · have e := small_price (u := away a b t s i 0) hi w (low_ratio pa d.lower l)
    exact ⟨e.1,by linarith [e.2]⟩
  have j : 2 ≤ i := by
    have k : (2:ℝ) ≤ i := by linarith
    exact_mod_cast k
  have u : (i:ℝ)+1 ≤ a := (not_le.mp fun z => hr.ne'
    (p.away_last (by linarith) z)).le
  have e := before_ratio pa d.lower u
  have q : 0 < 1/(4*a) := by positivity
  exact ⟨by nlinarith, near_price q (by linarith) e (failure_bound ha (not_le.mp l).le
    (div_pos hr w).le (p.retention d pa (not_le.mp l).le j))⟩

lemma Profile.col_price (p : Profile a ε s) (ha : 100000000 ≤ a)
    (hb : 1 ≤ b) (hab : b ≤ a) (hi : 0 < i) (hr : 0 < away a b t s 0 i) :
    expTerm (a+b) i ≤ target b a i ∧
    Roles.price i (expTerm (a+b) i) (target b a i) (away a b t s 0 i) ≤ 1/(4*a) := by
  have pa : 0 < a := by linarith
  have z : (i:ℝ) ≤ max b 9 := not_lt.mp fun e => hr.ne' (p.away_right e)
  refine cheap hi (expTerm_pos (by linarith) i) (by positivity) ?_
  rw [one_div,← div_eq_inv_mul,le_div_iff₀ (by positivity)]
  linarith [column_ratio ha hb hab z]

end Completion
end FinitePoissonSplitting
