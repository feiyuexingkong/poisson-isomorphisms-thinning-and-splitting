module

public import LowCounts
public import LowTail
public import CriticalBox

@[expose] public section

/-!
# Bounds shared by the minimum and the short ray above it

The strip permits independent variation of the two rates. Its width
also gives room for the two small, unequal corrections near the minimum.
-/
open Real Set PoissonGroups
noncomputable section
namespace FinitePoissonSplitting
namespace Minimum
open Arms

structure Strip (a b t : ℝ) : Prop where
  one : 1 ≤ t
  top : t ≤ 43/40
  al : 151434/100000*t ≤ a
  au : a ≤ 151436/100000*t
  bl : 106545/100000*t ≤ b
  bu : b ≤ 106547/100000*t
  el : 454645/100000*(1+151/100*(t-1)) ≤ exp a
  eu : exp a ≤ 454647/100000*(1+1605/1000*(t-1))
  fl : 290216/100000*(1+106/100*(t-1)) ≤ exp b
  fu : exp b ≤ 290217/100000*(1+111/100*(t-1))

variable {a b t : ℝ}

def x (a b : ℝ) := 1 - (exp b - 1)/(a+b)
def y (a b : ℝ) := 1 - x a b
def c (a b : ℝ) := a+b - w a b / x a b

def c5 (t : ℝ) := 29/100*t^3
def c4 (a b t : ℝ) := c a b - c5 t

structure Band (a b t : ℝ)  : Prop extends Strip a b t where
  pair : 0 ≤ D a b
  parity : 0 ≤ gap a b
  cap : gap a b ≤ 1/5
  tiny : d a b ≤ 1/10000

lemma p_eq (a b : ℝ) : p a b = (a+b)^2/2 := by norm_num [p,P,expTerm,Nat.factorial]

lemma D_eq (a b : ℝ) : D a b = (exp b*a^2-(a+b)^2)/2 := by
  norm_num [D,Q,p_eq,expTerm,Nat.factorial]
  ring

lemma xy (a b : ℝ) : x a b + y a b = 1 := by rw [y]; ring

namespace Strip

variable (r : Strip a b t)
include r

lemma pos : 0 < t := by linarith [r.one]
lemma loA : 151/100 ≤ a := by linarith [r.al,r.one]
lemma hiA : a ≤ 163/100 := by linarith [r.au,r.top]
lemma loB : 106/100 ≤ b := by linarith [r.bl,r.one]
lemma hiB : b ≤ 115/100 := by linarith [r.bu,r.top]
lemma loE : 454/100 ≤ exp a := by linarith [r.el,r.one]
lemma hiE : exp a ≤ 511/100 := by linarith [r.eu,r.top]
lemma loF : 29/10 ≤ exp b := by linarith [r.fl,r.one]
lemma hiF : exp b ≤ 315/100 := by linarith [r.fu,r.top]
lemma loL : 257979/100000*t ≤ a+b := by linarith [r.al,r.bl]
lemma hiL : a+b ≤ 257983/100000*t := by linarith [r.au,r.bu]
lemma l0 : 257/100 ≤ a+b := by linarith [r.loL,r.one]
lemma l1 : a+b ≤ 278/100 := by linarith [r.hiL,r.top]
lemma pa : 0 < a := by linarith [r.loA]
lemma pb : 0 < b := by linarith [r.loB]
lemma pl : 0 < a+b := add_pos r.pa r.pb
lemma cube_lo : 1 ≤ t^3 := one_le_pow₀ r.one
lemma cube_hi : t^3 ≤ 5/4 := by
  have p := pow_le_pow_left₀ r.pos.le r.top 3
  linarith

lemma regular : Regular a b := by
  have a0 := r.loA
  have b0 := r.loB
  have ap := r.pa
  have bp := r.pb
  refine ⟨by linarith,by linarith,by linarith [r.l1],?_,?_,?_⟩
  · unfold Q P expTerm
    calc
      _ ≤ (315/100:ℝ)*((163/100)^5/(5:ℕ).factorial) +
          (511/100:ℝ)*((115/100)^5/(5:ℕ).factorial) := by
        have := r.hiA
        have := r.hiB
        have := r.hiE
        have := r.hiF
        gcongr
      _ ≤ (257/100:ℝ)^6/(6:ℕ).factorial := by norm_num [Nat.factorial]
      _ ≤ _ := by gcongr; exact r.l0
  · unfold major Q expTerm
    calc
      _ ≤ 3/2*((278/100:ℝ)^8/(8:ℕ).factorial) := by gcongr; exact r.l1
      _ ≤ 29/10*((151/100:ℝ)^5/(5:ℕ).factorial) := by norm_num [Nat.factorial]
      _ ≤ _ := by have := r.loF; gcongr
  · unfold major Q expTerm
    calc
      _ ≤ 3/2*((278/100:ℝ)^10/(10:ℕ).factorial) := by gcongr; exact r.l1
      _ ≤ 454/100*((106/100:ℝ)^5/(5:ℕ).factorial) := by norm_num [Nat.factorial]
      _ ≤ _ := by have := r.loE; gcongr

lemma x_low : 22/100 ≤ x a b := by
  have h : (exp b - 1)/(a+b) ≤ 78/100 := (div_le_iff₀ r.pl).mpr
    (by linarith [r.fu,r.loL,r.top])
  unfold x
  linarith

lemma x_high : x a b ≤ 263/1000 - 42/100*(t-1) := by
  have v := mul_nonneg (sub_nonneg.mpr r.one) (sub_nonneg.mpr r.top)
  have w : 737/1000 + 42/100*(t-1) ≤ (exp b - 1)/(a+b) := by
    rw [le_div_iff₀ r.pl]
    have q := mul_le_mul_of_nonneg_left r.hiL
      (show 0 ≤ 737/1000 + 42/100*(t-1) by linarith [r.one])
    linarith [r.fl,r.one]
  unfold x
  linarith

lemma px : 0 < x a b := by linarith [r.x_low]
lemma xu : x a b ≤ 27/100 := by linarith [r.x_high,r.one]
lemma yl : 73/100 ≤ y a b := by linarith [r.xu,xy a b]
lemma yu : y a b ≤ 78/100 := by linarith [r.x_low,xy a b]
lemma py : 0 < y a b := by linarith [r.yl]
lemma p_low : 33/10 ≤ p a b := by
  rw [p_eq]
  linarith [pow_le_pow_left₀ (by norm_num) r.l0 2]
lemma p_high : p a b ≤ 4 := by
  rw [p_eq]
  linarith [pow_le_pow_left₀ r.pl.le r.l1 2]
lemma pp : 0 < p a b := by linarith [r.p_low]

lemma singleton_left : 1 + (a+b) - exp b = (a+b)*x a b := by
  rw [x,mul_sub,mul_div_cancel₀ _ r.pl.ne']
  ring

lemma singleton_right : exp b - 1 = (a+b)*y a b := by
  rw [y,mul_sub,← r.singleton_left]
  ring

end Strip
end Minimum
end FinitePoissonSplitting
