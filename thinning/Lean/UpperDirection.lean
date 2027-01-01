module

public import CircleBands

@[expose] public section

/-!
# Strict increase of the upper endpoints divided by source intensity
-/
open Real Set Filter MeasureTheory
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Tori.Bands
open Counts TV

variable {a b x v : ℝ}

variable {m k : ℕ} {c y : ℝ}

def coefficient (m k : ℕ) := ((m.choose 2 : ℝ) - m * k) / (m:ℝ)^2

def curve (c x : ℝ) := x - log (1+x+c*x^2)

def slopeAt (c x : ℝ) := 1 - (1 + 2*c*x) / (1+x+c*x^2)

lemma coefficient_mem (hm : 2 ≤ m) (hk : 2*k < m) :
    coefficient m k ∈ Ico (0:ℝ) (1/2) := by
  have p := card_pos hm
  have t : (2:ℝ)*k+1 ≤ m := by exact_mod_cast (show 2*k+1 ≤ m by omega)
  rw [coefficient,pairs hm]
  refine ⟨div_nonneg ?_ (sq_nonneg _),(div_lt_iff₀ (by positivity : 0 < (m:ℝ)^2)).mpr ?_⟩
  · linarith only [mul_le_mul_of_nonneg_left t p.le]
  · linarith only [p,mul_nonneg p.le (Nat.cast_nonneg (α := ℝ) k)]

lemma upper_curve (hm : 2 ≤ m) (hk : 2*k < m) (p : 0 ≤ a) :
    upper m a k = curve (coefficient m k) a := by
  have t : unassigned m a k = exp (-a)*(1+a+coefficient m k*a^2) := by
    rw [unassigned,pois_zero,pois_one,orbit,coefficient]
    ring
  have z := (coefficient_mem hm hk).1
  rw [upper,t,log_mul (exp_pos _).ne' (by positivity),log_exp,curve]
  ring

lemma curve_deriv (hc : 0 ≤ c) (hx : 0 ≤ x) : HasDerivAt (curve c) (slopeAt c x) x := by
  have d : HasDerivAt (fun y : ℝ => 1 + y + c*y^2) (1+2*c*x) x := by
    convert ((hasDerivAt_id' x).const_add 1).add (((hasDerivAt_id' x).pow 2).const_mul c) using 1
    norm_num
    ring
  exact (hasDerivAt_id' x).sub (d.log (by dsimp; positivity))

lemma slope_strict (hc : c ∈ Ico (0:ℝ) (1/2)) (hx : 0 ≤ x) (t : x < y) :
    slopeAt c x < slopeAt c y := by
  have hy := hx.trans t.le
  have p := hc.1
  rw [slopeAt,slopeAt,sub_lt_sub_iff_left,div_lt_div_iff₀ (by positivity) (by positivity)]
  have e : 0 < (y-x) * (1-2*c + c*(x+y) + 2*c^2*x*y) := by
    have q : 0 < 1-2*c := by linarith only [hc.2]
    have u := sub_pos.mpr t
    positivity
  linarith only [e]

lemma curve_continuous (hc : 0 ≤ c) (hx : 0 ≤ x) :
    ContinuousOn (curve c) (Icc x y) :=
  fun _ h => (curve_deriv hc (hx.trans h.1)).continuousAt.continuousWithinAt

lemma curve_secant (hc : c ∈ Ico (0:ℝ) (1/2)) (hx : 0 < x) (t : x < y) :
    curve c x / x < curve c y / y := by
  obtain ⟨r,hr,e⟩ := exists_hasDerivAt_eq_slope _ (slopeAt c) hx
    (curve_continuous hc.1 le_rfl) (fun _ h => curve_deriv hc.1 h.1.le)
  obtain ⟨s,hs,f⟩ := exists_hasDerivAt_eq_slope _ (slopeAt c) t
    (curve_continuous hc.1 hx.le) (fun _ h => curve_deriv hc.1 (hx.trans h.1).le)
  have z := slope_strict hc hr.1.le (hr.2.trans hs.1)
  rw [e,f,show curve c 0 = 0 by simp [curve],sub_zero,sub_zero,
    div_lt_div_iff₀ hx (sub_pos.mpr t)] at z
  rw [div_lt_div_iff₀ hx (hx.trans t)]
  linarith only [z]

lemma upper_secant (hm : 2 ≤ m) (hk : 2*k < m) (hx : 0 < x) (t : x < y) :
    upper m x k / x < upper m y k / y := by
  rw [upper_curve hm hk hx.le,upper_curve hm hk (hx.trans t).le]
  exact curve_secant (coefficient_mem hm hk) hx t

end Tori.Bands
end EquivariantThinning
