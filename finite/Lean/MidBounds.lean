module

public import MidTable

@[expose] public section

/-! # Rational bounds for the exponentials on the middle segment -/
open Real PoissonGroups
noncomputable section
namespace FinitePoissonSplitting
namespace Mid

def lo (x : ℝ) := 1 + x + x^2/2 + x^3/6
def hi (x : ℝ) := lo x + x^4/12

lemma series {x : ℝ} (l : 0 ≤ x) (u : x ≤ 1) : lo x ≤ exp x ∧ exp x ≤ hi x := by
  have e : |x| ≤ 1 := by rwa [abs_of_nonneg l]
  have a₁ := (abs_le.mp (exp_bound e (show 0 < 5 by norm_num))).1
  have a₂ := (abs_le.mp (exp_bound e (show 0 < 4 by norm_num))).2
  norm_num [Finset.sum_range_succ,Nat.factorial,abs_of_nonneg l] at a₁ a₂
  have k : 0 ≤ x^4 := by positivity
  have v : x^5 ≤ x^4 := by simpa [pow_succ] using mul_le_mul_of_nonneg_left u k
  unfold hi lo
  constructor <;> linarith

lemma left_base :
    1213211/100000 ≤ exp (a (3586/1000)) ∧ exp (a (3586/1000)) ≤ 1213212/100000 := by
  let x := a (3586/1000) / 4
  have e := abs_le.mp (exp_bound (x := x)
    (by norm_num [x,a]) (show 0 < 12 by norm_num))
  have l : 186631145/100000000 ≤ exp x := by
    norm_num [Finset.sum_range_succ,Nat.factorial,x,a] at e ⊢
    linarith
  have u : exp x ≤ 186631146/100000000 := by
    norm_num [Finset.sum_range_succ,Nat.factorial,x,a] at e ⊢
    linarith
  have w : exp (a (3586/1000)) = exp x ^ 4 := by
    rw [← exp_natCast_mul]
    congr 1
    unfold x
    norm_num
    ring
  rw [w]
  exact ⟨le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) l 4),
    (pow_le_pow_left₀ (exp_pos _).le u 4).trans (by norm_num)⟩

lemma right_base :
    297470/100000 ≤ exp (b (3586/1000)) ∧ exp (b (3586/1000)) ≤ 297471/100000 := by
  let x := b (3586/1000) / 2
  have e := abs_le.mp (exp_bound (x := x)
    (by norm_num [x,b]) (show 0 < 12 by norm_num))
  have l : 172473255/100000000 ≤ exp x := by
    norm_num [Finset.sum_range_succ,Nat.factorial,x,b] at e ⊢
    linarith
  have u : exp x ≤ 172473256/100000000 := by
    norm_num [Finset.sum_range_succ,Nat.factorial,x,b] at e ⊢
    linarith
  have w : exp (b (3586/1000)) = exp x ^ 2 := by
    rw [sq,←exp_add]
    congr 1
    unfold x
    ring
  rw [w]
  exact ⟨le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) l 2),
    (pow_le_pow_left₀ (exp_pos _).le u 2).trans (by norm_num)⟩

def alow (t : ℝ) := 1213211/100000 * lo (a (t-3586/1000))
def ahigh (t : ℝ) := 1213212/100000 * hi (a (t-3586/1000))
def blow (t : ℝ) := 297470/100000 * lo (b (t-3586/1000))
def bhigh (t : ℝ) := 297471/100000 * hi (b (t-3586/1000))

variable {t : ℝ}

namespace Segment
variable (h : Segment t)
include h

lemma exA : alow t ≤ exp (a t) ∧ exp (a t) ≤ ahigh t := by
  have l : 0 ≤ a (t-3586/1000) := by rw [a]; linarith [h.1]
  have e := series l (by rw [a]; linarith [h.2])
  rw [show a t = a (3586/1000) + a (t-3586/1000) by unfold a; ring,exp_add]
  exact ⟨mul_le_mul left_base.1 e.1 (by unfold lo; positivity) (exp_pos _).le,
    mul_le_mul left_base.2 e.2 (exp_pos _).le (by norm_num)⟩

lemma exB : blow t ≤ exp (b t) ∧ exp (b t) ≤ bhigh t := by
  have l : 0 ≤ b (t-3586/1000) := by rw [b]; linarith [h.1]
  have e := series l (by rw [b]; linarith [h.2])
  rw [show b t = b (3586/1000) + b (t-3586/1000) by unfold b; ring,exp_add]
  exact ⟨mul_le_mul right_base.1 e.1 (by unfold lo; positivity) (exp_pos _).le,
    mul_le_mul right_base.2 e.2 (exp_pos _).le (by norm_num)⟩

lemma param (hi : t < 4159/1000) :
    ∃ z : ℝ, 0 ≤ z ∧ t = (3586/1000 + 4159/1000*z)/(1+z) := by
  let z := (t-3586/1000)/(4159/1000-t)
  have p : 0 < 4159/1000-t := by linarith
  have q : 0 ≤ z := div_nonneg (sub_nonneg.mpr h.1) p.le
  refine ⟨z,q,(eq_div_iff (by positivity : (1+z:ℝ) ≠ 0)).mpr ?_⟩
  have v : z * (4159/1000-t) = t-3586/1000 := div_mul_cancel₀ _ p.ne'
  linarith

lemma vp : 0 < v t := by rw [v]; linarith [add_one_le_exp (b t),h.bpos]

end Segment

end Mid
end FinitePoissonSplitting
