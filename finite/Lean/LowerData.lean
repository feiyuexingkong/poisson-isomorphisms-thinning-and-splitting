module

public import TripleRates
public import LowerMove
public import UpperAlgebra

@[expose] public section

/-!
# Parameters of the lower-interval construction

Only three weak inequalities are needed. All other sign checks
will hold strictly along the closed diagonal segment.
-/
open Real PoissonGroups
noncomputable section
namespace FinitePoissonSplitting
namespace Lower
open Trial

def x (a : ℝ) := a^2/2
def z (a : ℝ) := a^3/6
def w (a : ℝ) := a^4/24
def v (b : ℝ) := exp b-1
def u (a b : ℝ) := v a - a - b
def p (a b : ℝ) := x (a+b)
def N (a b : ℝ) := z (a+b)
def q (a b : ℝ) := exp b * x a
def slack (a b : ℝ) := q a b - p a b
def spare (a b : ℝ) := p a b - u a b - v b
def delta (a b : ℝ) := x a * x b - z a - z b
def tail3 (a : ℝ) := v a - a - x a
def tail4 (a : ℝ) := tail3 a - z a
def m21 (a b : ℝ) := x a * b - tail4 a + tail3 b + b
def m12 (a b : ℝ) := x b * a - tail4 b + tail3 a - b
def m14 (a b : ℝ) := (a+1)*w b + expTerm b 5 - delta a b/2
def m23 (a b : ℝ) := x a * z b - w b + delta a b/2
def m24 (a b : ℝ) := x a * w b - expTerm b 5 + delta a b/2

def probA (a b : ℝ) := u a b / p a b
def probB (a b : ℝ) := v b / p a b
def highA (a b : ℝ) := q a b - u a b - m21 a b
def highB (a b : ℝ) := q b a - v b - m12 a b
def priceA (a b : ℝ) := highA a b / probB a b
def portionB (b : ℝ) := 1 - 4*b / (3*v b)
def plainB (a b : ℝ) := portionB b * slack b a
def priceB (a b : ℝ) := (highB a b - plainB a b) / (1-probB a b)
def remB (a b : ℝ) := q b a - priceB a b - plainB a b

def left (a b : ℝ) := three (slack a b) (q a b - priceA a b) (q a b)
def right (a b : ℝ) := three (remB a b) (slack b a - plainB a b) (remB a b)

def Budget (a b s h : ℝ) : Prop :=
  s * m23 a b < h * expTerm (a+b) 5 ∧
  s * m24 a b < h * expTerm (a+b) 6 ∧
  s * (x a * expTerm b 5) < h * expTerm (a+b) 7

structure OpenData (a b : ℝ) : Prop where
  al : 4/3 < a
  bl : 4/3 < b
  au : a < 2
  bu : b < 2
  pa : 0 < u a b
  pb : 0 < v b
  d : 0 < delta a b
  zz : delta a b < z a * z b
  one : 0 < m14 a b
  four : 0 < m14 b a
  ab : 0 < m12 a b
  ba : 0 < m21 a b
  la : 0 < highA a b
  lb : 0 < highB a b
  pl : 0 < portionB b
  pu : portionB b < 1
  pr : 0 < priceB a b
  ar : priceA a b < q a b
  br : 0 < remB a b
  qa : probA a b * N a b < slack a b + remB a b
  ua : slack a b + remB a b < (probA a b + 2*probB a b)*N a b
  qr : (1+probA a b-probB a b)*N a b < q a b + remB a b
  ur : q a b + remB a b < (1+probA a b+probB a b)*N a b
  ca : Budget a b (priceA a b) (highA a b)
  cb : Budget b a (priceB a b) (highB a b)

structure Range (a b : ℝ) : Prop extends OpenData a b where
  sa : 0 ≤ slack a b
  sb : 0 ≤ slack b a
  sp : 0 ≤ spare a b

variable {a b : ℝ}

lemma x_eq (c : ℝ) : expTerm c 2 = x c := by norm_num [expTerm,Nat.factorial,x]
lemma z_eq (c : ℝ) : expTerm c 3 = z c := by norm_num [expTerm,Nat.factorial,z]
lemma w_eq (c : ℝ) : expTerm c 4 = w c := by norm_num [expTerm,Nat.factorial,w]
lemma p_eq (a b : ℝ) : expTerm (a+b) 2 = p a b := x_eq _
lemma N_eq (a b : ℝ) : expTerm (a+b) 3 = N a b := z_eq _
lemma p_swap (a b : ℝ) : p b a = p a b := by rw [p,p,add_comm]
lemma delta_swap (a b : ℝ) : delta b a = delta a b := by unfold delta; ring

namespace Range
variable (h : Range a b)

lemma apos (h : Range a b) : 0 < a := by linarith [h.al]
lemma bpos (h : Range a b) : 0 < b := by linarith [h.bl]
lemma ppos (h : Range a b) : 0 < p a b := by rw [← p_eq]; exact expTerm_pos (add_pos h.apos h.bpos) _
lemma qpos (h : Range a b) : 0 < q a b := by
  rw [q,← x_eq]
  exact mul_pos (exp_pos _) (expTerm_pos h.apos _)

include h

lemma alpha_pos : 0 < probA a b := div_pos h.pa h.ppos

lemma beta_pos : 0 < probB a b := div_pos h.pb h.ppos

lemma bound : probA a b + probB a b ≤ 1 := by
  rw [probA,probB,← add_div,div_le_iff₀ h.ppos]
  have e := h.sp
  unfold spare at e
  linarith

lemma beta_lt : probB a b < 1 := by linarith [h.alpha_pos,h.bound]

lemma plain_nonneg : 0 ≤ plainB a b := mul_nonneg h.pl.le h.sb

lemma price_pos : 0 < priceA a b := div_pos h.la h.beta_pos

lemma price_eq : probB a b * priceA a b = highA a b :=
  mul_div_cancel₀ _ h.beta_pos.ne'

lemma priceB_eq : (1-probB a b) * priceB a b = highB a b - plainB a b :=
  mul_div_cancel₀ _ (sub_pos.mpr h.beta_lt).ne'

lemma apl : probA a b * p a b = u a b := div_mul_cancel₀ _ h.ppos.ne'

lemma bpl : probB a b * p a b = v b := div_mul_cancel₀ _ h.ppos.ne'

lemma left_avg : avg (probA a b) (probB a b) (left a b) = m21 a b := by
  rw [avg_three]
  change probA a b * slack a b + probB a b * (q a b - priceA a b) +
    (1-probA a b-probB a b)*q a b = m21 a b
  have r := h.price_eq
  unfold highA at r
  unfold slack
  linarith [h.apl]

lemma right_avg : avg (probA a b) (probB a b) (right a b) = m12 a b := by
  rw [avg_three]
  change probA a b * remB a b + probB a b * (slack b a - plainB a b) +
    (1-probA a b-probB a b)*remB a b = m12 a b
  have r := h.priceB_eq
  unfold highB at r
  rw [slack,p_swap,remB]
  linarith [h.bpl]

theorem contest : Contest (probA a b) (probB a b) (N a b) (left a b) (right a b) := by
  have e : 0 ≤ slack b a - plainB a b :=
    sub_nonneg.mpr (mul_le_of_le_one_left h.sb h.pu.le)
  refine ⟨?_,h.beta_pos,?_,?_,?_,?_,h.qa.le,h.ua.le,h.qr.le,h.ur.le⟩
  · rw [← N_eq]
    exact expTerm_pos (add_pos h.apos h.bpos) _
  · intro i
    fin_cases i
    · exact h.sa
    · exact sub_nonneg.mpr h.ar.le
    · exact h.qpos.le
  · intro i
    fin_cases i
    · exact h.br.le
    · exact e
    · exact h.br.le
  · intro i
    fin_cases i
    · exact add_pos_of_nonneg_of_pos h.sa h.br
    · exact add_pos_of_pos_of_nonneg (sub_pos.mpr h.ar) e
    · exact add_pos h.qpos h.br
  · rw [h.left_avg,h.right_avg]
    unfold m21 m12 tail4 N z x
    ring

end Range
end Lower
end FinitePoissonSplitting
