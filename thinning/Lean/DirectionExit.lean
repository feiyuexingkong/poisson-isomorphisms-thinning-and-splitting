module

public import DirectionEntry

@[expose] public section

/-!
# The singleton constraint gives the unique exit point
-/
open Real Set Filter MeasureTheory
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Tori.Bands
open Counts TV

variable {a b x v : ℝ}

variable {m k j : ℕ} {f : ℝ → ℝ} {y : ℝ}

lemma scale_formula (hm : 2 ≤ m) (hx : 0 < x) (z : ℝ) :
    scale m x z = ((z/x) * exp (-z) * m) / pois x 1 := by
  have p := card_pos hm
  rw [scale,orbit,pois_one,pois_one]
  field_simp

lemma scale_continuous (hm : 2 ≤ m) (hc : Continuous f) (hx : 0 < x) :
    ContinuousOn (fun y => scale m y (f y)) (Icc x v) := by
  have g : Continuous (fun y => pois (f y) 1) := by simp only [pois_one]; fun_prop
  have q : Continuous (fun y => (m:ℝ) * orbit m y 2) := by unfold orbit; fun_prop
  exact g.continuousOn.div q.continuousOn fun y hy =>
    (mul_pos (card_pos hm) (orbit_pos hm (hx.trans_le hy.1) _)).ne'

lemma scale_mixed (hm : 2 ≤ m) (hx : 0 < x) (z : ℝ) :
    (k:ℝ) < scale m x z ↔ mixed m x k < pois z 1 := by
  rw [scale,lt_div_iff₀ (mul_pos (card_pos hm) (orbit_pos hm hx 2)),mixed]
  ring_nf

namespace Direction

variable (d : Direction m f)
include d

lemma strict (hx : 0 < x) (u : x < y) (hy : y ≤ cap m) :
    scale m y (f y) < scale m x (f x) := by
  have p := hx.trans u
  rw [scale_formula d.card p,scale_formula d.card hx]
  have a : 0 < pois x 1 := by rw [pois_one]; positivity
  have l : pois x 1 < pois y 1 :=
    low_single p (hy.trans ((cap_small d.card).trans (by norm_num))) u
  have nf := d.pos _ p
  have z := card_pos d.card
  have h := mul_le_mul (d.ratio _ _ hx u.le) (exp_le_exp.mpr (neg_le_neg (d.mono u.le)))
    (exp_pos _).le (div_pos (d.pos _ hx) hx).le
  exact (div_lt_div_of_pos_left (by positivity) a l).trans_le
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h z.le) a.le)

lemma tip_scale : scale m (cap m) (f (cap m)) < 1 := by
  have p := cap_pos d.card
  have y := d.card
  have t : pois (f (cap m)) 1 < mixed m (cap m) (0+1) :=
    (low_single (upper_pos y p le_rfl (by omega : 2*0 < m))
      (upper_mem y p le_rfl (by omega)).2 d.tip).trans (upper_gaps y p le_rfl (by omega)).2
  rw [scale,div_lt_one (mul_pos (card_pos y) (orbit_pos y p _))]
  simpa [mixed] using t

lemma exit_point (hk : 2*k < m) (h : 0 < x) (u : x < cap m) (e : f x = upper m x k) :
    ∃ y, x < y ∧ y ≤ cap m ∧ (k = 0 ∧ y = cap m ∨ (k:ℝ) = scale m y (f y)) := by
  by_cases t : k = 0
  · exact ⟨_,u,le_rfl,Or.inl ⟨t,rfl⟩⟩
  have z : (k:ℝ) < scale m x (f x) := by
    rw [scale_mixed d.card h,e]
    exact (upper_gaps d.card h u.le hk).1
  have q : scale m (cap m) (f (cap m)) < k :=
    d.tip_scale.trans_le (by exact_mod_cast Nat.pos_of_ne_zero t)
  obtain ⟨y,hy,eq⟩ := intermediate_value_Icc' u.le (scale_continuous d.card d.cont h)
    (show (k:ℝ) ∈ Icc (scale m (cap m) (f (cap m))) (scale m x (f x)) from ⟨q.le,z.le⟩)
  refine ⟨y,lt_of_le_of_ne hy.1 ?_,hy.2,Or.inr eq.symm⟩
  rintro rfl
  exact z.ne eq.symm

lemma exit_iff (hx : 0 < x) (u : x ≤ cap m) (hy : 0 < y) (v : y ≤ cap m)
    (e : k = 0 ∧ y = cap m ∨ (k:ℝ) = scale m y (f y)) :
    (k:ℝ) ≤ scale m x (f x) ↔ x ≤ y := by
  rcases e with ⟨rfl,rfl⟩|e
  · rw [Nat.cast_zero]
    exact iff_of_true (scale_nonneg d.card hx (d.pos _ hx).le) u
  rw [e]
  rcases lt_trichotomy x y with z|rfl|z
  · exact iff_of_true (d.strict hx z v).le z.le
  · exact iff_of_true le_rfl le_rfl
  · exact iff_of_false (d.strict hy z u).not_ge z.not_ge

end Direction

end Tori.Bands
end EquivariantThinning
