module

public import InnerBlocks

@[expose] public section

/-!
# Two-sided length distortion on the entire unrestricted interval
-/
open MeasureTheory Set Filter IIDCloud
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Tori.Circles
open Counts TV Bands

variable {m k : ℕ} {a b : ℝ}

open Real Large
variable {x y s t : ℝ}

def cost (m : ℕ) (a : ℝ) := m * orbit m a 2
def endpoint (m : ℕ) (a : ℝ) := scale m a (U a)
def menu (m : ℕ) (a : ℝ) := if h : 2 ≤ m then feasible h a else ∅
def proportion (m : ℕ) (a : ℝ) := volume.real (menu m a) / U a

def back (m : ℕ) (a s : ℝ) :=
  if h : ∃ b ∈ Icc 0 (U a), scale m a b = s then h.choose else 0

structure Regime (m : ℕ) (a : ℝ) : Prop where
  size : 48 ≤ m
  pos : 0 < a
  tiny : a ≤ 1/16

namespace Regime
variable (r : Regime m a)
include r

lemma card : 2 ≤ m := by have := r.size; omega
lemma unit : a ≤ 1 := r.tiny.trans (by norm_num)
lemma strict : 0 < 1 - 2*a := by linarith only [r.tiny]
lemma cost_pos : 0 < cost m a := mul_pos (card_pos r.card) (orbit_pos r.card r.pos _)
lemma menu_eq : menu m a = feasible r.card a := dite_eq_left r.card
lemma menu_subset : menu m a ⊆ Icc 0 (U a) := by
  rw [r.menu_eq]
  intro b h
  exact ⟨h.1.1,(low_band (equal r.card).law r.pos r.unit h.1.1 h.1.2).mp
    (feasible_mono (empty_subset _) h.2)⟩

lemma order : StrictMonoOn (scale m a) (Icc 0 (U a)) := by
  have e : Icc 0 (U a) ⊆ Icc (0:ℝ) 1 :=
    Icc_subset_Icc_right ((U_lt_self r.pos).le.trans r.unit)
  exact fun _ p _ q h => div_lt_div_of_pos_right (monotone_p1 (e p) (e q) h) r.cost_pos

lemma slope (u : 0 ≤ x) (v : y ≤ U a) (l : x ≤ y) :
    (1-2*a)*(y-x) ≤ pois y 1 - pois x 1 ∧ pois y 1 - pois x 1 ≤ y-x := by
  have h := v.trans (U_lt_self r.pos).le
  have p := sub_nonneg.mpr l
  have q := exp_le_one_iff.mpr (neg_nonpos.mpr u)
  have k := exp_le_exp.mpr (neg_le_neg l)
  have c : exp (-x) - exp (-y) ≤ y-x := by
    have w := mul_le_mul_of_nonneg_left (add_one_le_exp (x-y)) (exp_pos (-x)).le
    rw [← exp_add,show -x+(x-y) = -y by ring] at w
    linarith only [w,mul_le_of_le_one_left p q]
  have e : 1-a ≤ exp (-y) := by linarith only [add_one_le_exp (-y),h]
  rw [pois_one,pois_one]
  exact ⟨by linarith only [mul_le_mul_of_nonneg_right e p,
      mul_le_mul_of_nonneg_left c u,mul_le_mul_of_nonneg_right (l.trans h) p],
    by linarith only [mul_le_of_le_one_left p (k.trans q),mul_le_mul_of_nonneg_left k u]⟩

lemma top_bounds : endpoint m a ∈ Icc ((m:ℝ)/2) ((m:ℝ)*(1+a)/2) := by
  have p := card_pos r.card
  have q := r.pos
  have e : endpoint m a = (m:ℝ)*((1+a)*U a/a^2) := by
    rw [endpoint,scale,pois_one,exp_U q.le,orbit]
    field_simp
  rw [e,mul_div_assoc]
  have h := (div_le_iff₀ (by positivity : 0 < 2*(1+a))).mp (U_lower q.le)
  constructor
  · rw [← mul_one_div (m:ℝ)]
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀ (by positivity)).mpr
      (by linarith only [h])) p.le
  · refine mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).mpr ?_) p.le
    linarith only [mul_le_mul_of_nonneg_left (U_upper q.le) (show 0 ≤ 1+a by positivity)]

lemma back_spec (e : s ∈ Icc 0 (endpoint m a)) :
    back m a s ∈ Icc 0 (U a) ∧ scale m a (back m a s) = s := by
  have h : ∃ b ∈ Icc 0 (U a), scale m a b = s := scale_range m r.pos e
  rw [back,dite_eq_left h]
  exact h.choose_spec

lemma back_le (p : s ∈ Icc 0 (endpoint m a)) (q : t ∈ Icc 0 (endpoint m a)) :
    back m a s ≤ back m a t ↔ s ≤ t := by
  rw [← r.order.le_iff_le (r.back_spec p).1 (r.back_spec q).1,
    (r.back_spec p).2,(r.back_spec q).2]

lemma length_bounds (p : 0 ≤ s) (q : t ≤ endpoint m a) (l : s ≤ t) :
    cost m a * (t-s) ≤ back m a t - back m a s ∧
      (1-2*a)*(back m a t - back m a s) ≤ cost m a * (t-s) := by
  have u := r.back_spec (show s ∈ Icc 0 (endpoint m a) from ⟨p,l.trans q⟩)
  have v := r.back_spec (show t ∈ Icc 0 (endpoint m a) from ⟨p.trans l,q⟩)
  have h := r.slope u.1.1 v.1.2 ((r.back_le ⟨p,l.trans q⟩ ⟨p.trans l,q⟩).mpr l)
  have e : cost m a * (t-s) = pois (back m a t) 1 - pois (back m a s) 1 := by
    have w := r.cost_pos
    conv_lhs => rw [← v.2,← u.2,scale,scale]
    change cost m a * (_ / cost m a - _ / cost m a) = _
    rw [mul_sub,mul_div_cancel₀ _ w.ne',mul_div_cancel₀ _ w.ne']
  rw [e]
  exact h.symm

end Regime

end Tori.Circles
end EquivariantThinning
