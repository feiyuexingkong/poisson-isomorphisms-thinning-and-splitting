module

public import FreeBounds

@[expose] public section

/-! # Local crossing equations with two free columns -/
open MeasureTheory Set Filter Function Real PoissonGroups
open scoped Topology
noncomputable section
namespace FinitePoissonSplitting
namespace Closing


abbrev CountSeq := ℕ → ℝ

def lag (f : CountSeq) : CountSeq
  | 0 => 0
  | i+1 => f i

def slope (a b : ℝ) (K R M i : ℕ) := gain a b i - across a b K R M i
def gap (a b : ℝ) (K R M i : ℕ) := flow a b i - across a b K R M i * mass a i

def provisional (a b : ℝ) (K R M i : ℕ) :=
  (slope a b K R M i - 1/5) / (1+(i:ℝ)/a)

/-- U_i = Y_i + Z_{i-1}. At the last two indices the upper coupling fixes its value. -/
def control (a b : ℝ) (K R M : ℕ) (e : ℝ) (i : ℕ) :=
  if i+2 < K then (provisional a b K R M i + e) * mass a i
  else if i+2 = K then flow a b (i+1) - mass (a+b) (i+3)
  else if i+1 = K then mass (a+b) (i+2)
  else 0

def lowerZ (a b : ℝ) (K R M : ℕ) (e : ℝ) (i : ℕ) :=
  if i < K then gap a b K R M i - control a b K R M e i -
    lag (control a b K R M e) i else 0

def lowerY (a b : ℝ) (K R M : ℕ) (e : ℝ) (i : ℕ) :=
  if i < K then control a b K R M e i - lag (lowerZ a b K R M e) i else 0

def lowerEnd (a b : ℝ) (K R M : ℕ) (e : ℝ) (i : ℕ) :=
  if i < K then mass a i - line a b K R M i * mass a i - lowerY a b K R M e i -
    lowerZ a b K R M e i else 0

variable {a b e : ℝ} {K R M i : ℕ}

lemma gap_eq (ha : 0 < a) (b : ℝ) (K R M i : ℕ) :
    gap a b K R M i = slope a b K R M i * mass a i := by
  rw [gap,slope,sub_mul,gain_eq ha]

lemma lowerZ_off (a b : ℝ) (R M : ℕ) (e : ℝ) (hi : K ≤ i) :
    lowerZ a b K R M e i = 0 := ite_eq_right hi.not_gt
lemma lowerY_off (a b : ℝ) (R M : ℕ) (e : ℝ) (hi : K ≤ i) :
    lowerY a b K R M e i = 0 := ite_eq_right hi.not_gt
lemma lowerEnd_off (a b : ℝ) (R M : ℕ) (e : ℝ) (hi : K ≤ i) :
    lowerEnd a b K R M e i = 0 := ite_eq_right hi.not_gt

namespace Ready
variable (h : Ready a b K R M)
include h

lemma lowerZ_last (e : ℝ) (hi : i+1 = K) : lowerZ a b K R M e i = 0 := by
  have w := h.Klo
  cases i with
  | zero => omega
  | succ i =>
    rw [lowerZ,ite_eq_left (by omega),lag,gap,h.across_off (by omega),zero_mul,
      control,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega),
      control,ite_eq_right (by omega),ite_eq_left (by omega)]
    ring

lemma lowerZ_support (e : ℝ) (hi : K ≤ i+1) : lowerZ a b K R M e i = 0 := by
  rcases hi.eq_or_lt with w|w
  · exact h.lowerZ_last e w.symm
  exact lowerZ_off _ _ _ _ _ (by omega)

omit h in
lemma lowerZ_split (e : ℝ) (hi : i < K) :
    lowerZ a b K R M e i = gap a b K R M i - control a b K R M e i -
      lag (control a b K R M e) i := ite_eq_left hi

omit h in
lemma lowerY_split (e : ℝ) (hi : i < K) :
    lowerY a b K R M e i + lag (lowerZ a b K R M e) i =
      control a b K R M e i := by
  rw [lowerY,ite_eq_left hi,sub_add_cancel]

omit h in
lemma final_control (e : ℝ) (hi : i+1 = K) :
    control a b K R M e i = mass (a+b) (K+1) := by
  rw [control,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left hi,
    show i+2=K+1 by omega]

end Ready

end Closing
end FinitePoissonSplitting
