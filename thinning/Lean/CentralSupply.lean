module

public import CenterGuide

@[expose] public section

/-!
# Poisson mass after adding one central point
-/
open MeasureTheory Set Filter IIDCloud
open scoped Classical
noncomputable section
namespace EquivariantThinning.Tori.Late.Cycle
open Cube EquivariantThinning.Ordering Repair

variable {p n : ℕ} [Fact p.Prime] {S : Type*} [MeasurableSpace S]
open Family Counts TV CircleRows
namespace Density
variable (D : Density)

open Rounding Real
variable {a b : ℝ}

abbrev plus (z : Vec p) := duplicate z none

def less (z : Vec p) (i : L p) := if i = none then z i - 1 else z i

omit [Fact p.Prime] in
lemma less_plus (z : Vec p) : less (plus z) = z := by
  funext i
  by_cases h : i = none <;> simp [less,plus,duplicate,h]

omit [Fact p.Prime] in
lemma plus_less {z : Vec p} (u : 0 < z none) : plus (less z) = z := by
  funext i
  by_cases h : i = none
  · subst i
    simp [plus,less,duplicate,Nat.sub_add_cancel u]
  simp [plus,less,duplicate,h]

omit [Fact p.Prime] in
lemma plus_injective : Function.Injective (plus (p := p)) := Function.LeftInverse.injective less_plus

omit [Fact p.Prime] in
@[simp] lemma plus_none (z : Vec p) : plus z none = z none + 1 := by simp [plus,duplicate]

omit [Fact p.Prime] in
lemma plus_range (z : Vec p) : z ∈ range plus ↔ 0 < z none := by
  constructor
  · rintro ⟨y,rfl⟩
    rw [plus_none]
    omega
  exact fun h => ⟨_,plus_less h⟩

def factor (z : Vec p) := ∏ i, (D.model p).w i ^ z i / (z i).factorial

lemma row_eq (a : ℝ) (z : Vec p) :
    (D.model p).rowProb a z = exp (-a) * a^(CircleRows.length z) * D.factor z := by
  simp only [rowProb,pois,Finset.prod_div_distrib,Finset.prod_mul_distrib,← Real.exp_sum,
    Finset.sum_neg_distrib,← Finset.mul_sum,(D.model p).total,mul_one,mul_pow,
    Finset.prod_pow_eq_pow_sum,factor,CircleRows.length]
  ring

lemma factor_plus (z : Vec p) :
    D.factor (plus z) = D.factor z * D.c / ((z none : ℝ)+1) := by
  have e (i) : plus z (some i) = z (some i) := by simp [plus,duplicate]
  rw [factor,factor,Fintype.prod_option,Fintype.prod_option,plus_none]
  simp only [e,pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,
    show (D.model p).w none = D.c from rfl]
  rw [div_mul_eq_div_div]
  ring

def ratio (a b : ℝ) (z : Vec p) :=
  exp (-b) * b^(CircleRows.length z) * ((z none : ℝ)+1) /
    (exp (-a) * a^(CircleRows.length z+1) * D.c)

lemma ratio_eq (h : 0 < a) (b : ℝ) (z : Vec p) :
    (D.model p).rowProb a (plus z) * D.ratio a b z = (D.model p).rowProb b z := by
  rw [row_eq,row_eq,length_add,factor_plus,ratio]
  have u := D.c_pos
  field_simp

lemma ratio_range (d : D.a ≤ 1/4) (w : Window a b) (z : Vec p)
    (t : 2 ≤ CircleRows.length z) : D.ratio a b z ∈ Icc (0:ℝ) 1 := by
  let m := CircleRows.length z
  have n : (z none : ℝ) ≤ m := by
    exact_mod_cast (Finset.single_le_sum (f := z) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ none) : z none ≤ m)
  have h := D.c_pos
  have u := w.lo
  have q := w.pos
  have v := U_pos w.pos
  refine ⟨by unfold ratio; positivity,(div_le_one (by positivity)).mpr ?_⟩
  calc
    _ ≤ exp (-a) * (1+a) * (U a)^m * ((m:ℝ)+1) :=
      mul_le_mul (w.capped (by omega : 1 ≤ CircleRows.length z))
        (add_le_add_left n _) (by positivity) (by positivity)
    _ ≤ exp (-a)*2*((U a)^m*((m:ℝ)+1)) := by
      rw [mul_assoc _ ((U a)^m)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith only [w.small]) (by positivity)) (by positivity)
    _ ≤ exp (-a) * a^(m+1) * D.c := by
      have k := ratio_low w.pos w.small v.le le_rfl _ t
      change 3 * (U a)^m * (m + 1 : ℝ) ≤ a^(m+1) at k
      linarith only [mul_le_mul_of_nonneg_left k (exp_pos (-a)).le,
        mul_le_mul_of_nonneg_left (D.center_low d)
          (show 0 ≤ exp (-a)*a^(m+1) by positivity),
        show 0 ≤ exp (-a)*a^(m+1) by positivity]

end Density
end EquivariantThinning.Tori.Late.Cycle
