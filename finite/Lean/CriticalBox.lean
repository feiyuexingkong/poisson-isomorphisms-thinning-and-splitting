module

public import ExpCorners

@[expose] public section

/-! # A verified enclosure for both intensities and their total -/
open Real Set
noncomputable section
namespace FinitePoissonSplitting
namespace Minimum

variable {a b x y c d : ℝ}

def curve (b : ℝ) := b / (exp (b/2)-1)

lemma exp_sq {x y t : ℝ} (p : 0 < x) (l : x ≤ exp (t/2)) (u : exp (t/2) ≤ y) :
    x^2 ≤ exp t ∧ exp t ≤ y^2 := by
  have h : exp t = exp (t/2)^2 := by rw [sq,← exp_add]; ring_nf
  rw [h]
  constructor <;> gcongr

lemma cosh_bounds (p : 0 < x) (l : x ≤ exp c) (u : exp c ≤ y) :
    (x + 1/y)/2 ≤ cosh c ∧ cosh c ≤ (y + 1/x)/2 := by
  rw [cosh_eq,exp_neg,← one_div]
  exact ⟨by gcongr,by gcongr⟩

lemma curve_bounds {t T : ℝ}
    (h : t ≤ exp (b/2) ∧ exp (b/2) ≤ T) (p : 1 < t)
    (l : 0 < c) (u : 0 < d) (v : c*(T-1) ≤ b) (w : b ≤ d*(t-1)) :
    c ≤ curve b ∧ curve b ≤ d := by
  have s : 0 < exp (b/2)-1 := by linarith [h.1]
  rw [curve,le_div_iff₀ s,div_le_iff₀ s]
  constructor
  · exact le_trans (by gcongr; exact h.2) v
  · exact le_trans w (by gcongr; exact h.1)

lemma left_gap : gap (curve (10654570473000/10000000000000)) (10654570473000/10000000000000) < 0 := by
  have v := curve_bounds (c := 15143491956197/10000000000000) (d := 15143491956213/10000000000000)
    left_exp (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have s := exp_sq (by norm_num : (0:ℝ) < 21322432569676/10000000000000)
    (left_lo.trans (exp_le_exp.mpr (div_le_div_of_nonneg_right v.1 (by norm_num))))
    ((exp_le_exp.mpr (div_le_div_of_nonneg_right v.2 (by norm_num))).trans left_hi)
  have q := exp_sq (by norm_num : (0:ℝ) < 17035742154986/10000000000000) left_exp.1 left_exp.2
  have z := (cosh_bounds (by norm_num) s.1 s.2).2
  have r := (cosh_bounds (by norm_num) q.1 q.2).2
  have k := mul_le_mul z r (cosh_pos _).le (by norm_num)
  unfold gap
  linarith only [v.2,s.1,q.1,k]

lemma right_gap : 0 < gap (curve (10654570475000/10000000000000)) (10654570475000/10000000000000) := by
  have v := curve_bounds (c := 15143491955372/10000000000000) (d := 15143491955388/10000000000000)
    right_exp (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have s := exp_sq (by norm_num : (0:ℝ) < 21322432568796/10000000000000)
    (right_lo.trans (exp_le_exp.mpr (div_le_div_of_nonneg_right v.1 (by norm_num))))
    ((exp_le_exp.mpr (div_le_div_of_nonneg_right v.2 (by norm_num))).trans right_hi)
  have q := exp_sq (by norm_num : (0:ℝ) < 17035742156690/10000000000000) right_exp.1 right_exp.2
  have z := (cosh_bounds (by norm_num) s.1 s.2).1
  have r := (cosh_bounds (by norm_num) q.1 q.2).1
  have k := mul_le_mul z r (by norm_num) (cosh_pos _).le
  unfold gap
  linarith only [v.1,s.2,q.2,k]

structure Box (a b : ℝ) : Prop where
  al : 1514349195/1000000000 ≤ a
  au : a ≤ 1514349196/1000000000
  bl : 10654570473/10000000000 ≤ b
  bu : b ≤ 10654570475/10000000000
  el : 454646/100000 ≤ exp a
  eu : exp a ≤ 454647/100000
  fl : 290216/100000 ≤ exp b
  fu : exp b ≤ 290217/100000

lemma box_curve (b : ℝ)
    (hb : b ∈ Icc (10654570473000/10000000000000) (10654570475000/10000000000000)) :
    Box (curve b) b := by
  have u := left_exp.1.trans (exp_le_exp.mpr (div_le_div_of_nonneg_right hb.1 (by norm_num)))
  have w := (exp_le_exp.mpr (div_le_div_of_nonneg_right hb.2 (by norm_num))).trans right_exp.2
  have v := curve_bounds (b := b) (c := 1514349195/1000000000) (d := 1514349196/1000000000)
    ⟨u,w⟩ (by norm_num) (by norm_num) (by norm_num) (by linarith [hb.1]) (by linarith [hb.2])
  have s := exp_sq (by norm_num : (0:ℝ) < 2132243/1000000)
    (box_lo.trans (exp_le_exp.mpr (div_le_div_of_nonneg_right v.1 (by norm_num))))
    ((exp_le_exp.mpr (div_le_div_of_nonneg_right v.2 (by norm_num))).trans box_hi)
  have q := exp_sq (by norm_num) u w
  exact ⟨v.1,v.2,by linarith [hb.1],by linarith [hb.2],
    by linarith [s.1],by linarith [s.2],by linarith [q.1],by linarith [q.2]⟩

theorem critical_box (h : Critical a b) : Box a b := by
  let S := Icc (10654570473000/10000000000000 : ℝ) (10654570475000/10000000000000)
  have pos : ∀ t ∈ S, 0 < t := fun t ht => by linarith [ht.1]
  have nonzero : ∀ t ∈ S, exp (t/2)-1 ≠ 0 :=
    fun t ht => (sub_pos.mpr (one_lt_exp_iff.mpr (by linarith [pos t ht]))).ne'
  have c : ContinuousOn curve S := by
    unfold curve
    exact continuousOn_id.div (by fun_prop) nonzero
  have m : ContinuousOn (fun t => gap (curve t) t) S := by
    unfold gap
    fun_prop
  obtain ⟨t,ht,zero⟩ := intermediate_value_Icc (by norm_num) m ⟨left_gap.le,right_gap.le⟩
  have k := box_curve t ht
  have e : curve t + t = exp (t/2)*curve t := by
    unfold curve
    have z := nonzero t ht
    field_simp
    ring
  have v : Critical (curve t) t := by
    refine ⟨pos t ht,by linarith [k.al,k.bu],by linarith [k.au,k.bu],?_,?_,zero⟩
    · rw [cosh_eq]
      linarith [k.el,exp_pos (-(curve t))]
    · rw [e,mul_pow,sq (exp _),← exp_add,show t/2+t/2 = t by ring]
  obtain ⟨rfl,rfl⟩ := h.unique v
  exact k

theorem critical_total (h : Critical a b) :
    257980624/100000000 < a+b ∧ a+b < 257980625/100000000 := by
  have k := critical_box h
  constructor <;> linarith [k.al,k.au,k.bl,k.bu]

end Minimum
end FinitePoissonSplitting
