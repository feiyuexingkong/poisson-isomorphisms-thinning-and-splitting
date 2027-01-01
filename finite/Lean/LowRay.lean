module

public import LowStrip

@[expose] public section

/-! # The line segment from the minimum up to total 2 log 4 -/
open Real Set
noncomputable section
namespace FinitePoissonSplitting
namespace Minimum

variable {a b t : ℝ}

lemma exp_chord {c u : ℝ} (lo : 1 ≤ t) (hi : t ≤ 43/40)
    (hu : exp (c*(3/40)) ≤ 1 + u*(3/40)) : exp (c*(t-1)) ≤ 1+u*(t-1) := by
  let v := 40/3*(t-1)
  have v0 : 0 ≤ v := by unfold v; linarith
  have v1 : 0 ≤ 1-v := by unfold v; linarith
  have h := convexOn_exp.2 (mem_univ 0) (mem_univ (c*(3/40))) v1 v0 (by ring)
  simp only [smul_eq_mul,mul_zero,zero_add,exp_zero,mul_one] at h
  rw [show v*(c*(3/40)) = c*(t-1) by unfold v; ring] at h
  have w := mul_le_mul_of_nonneg_left hu v0
  unfold v at *
  linarith

lemma exp_chord_left (lo : 1 ≤ t) (hi : t ≤ 43/40) :
    exp (151436/100000*(t-1)) ≤ 1 + 1605/1000*(t-1) := by
  refine exp_chord lo hi ?_
  refine (exp_bound' (by norm_num) (by norm_num) (show 0 < 8 by norm_num)).trans ?_
  norm_num [Finset.sum_range_succ,Nat.factorial]

lemma exp_chord_right (lo : 1 ≤ t) (hi : t ≤ 43/40) :
    exp (106547/100000*(t-1)) ≤ 1 + 111/100*(t-1) := by
  refine exp_chord lo hi ?_
  refine (exp_bound' (by norm_num) (by norm_num) (show 0 < 8 by norm_num)).trans ?_
  norm_num [Finset.sum_range_succ,Nat.factorial]

lemma exp_rate (a t : ℝ) : exp (a*t) = exp a * exp (a*(t-1)) := by
  rw [← exp_add]; ring_nf

lemma ray_strip (h : Critical a b) (lo : 1 ≤ t) (hi : t ≤ 43/40) : Strip (a*t) (b*t) t := by
  have k := critical_box h
  have p : 0 < t := by linarith
  have s : 0 ≤ t-1 := by linarith
  have la : 151434/100000 ≤ a := by linarith [k.al]
  have ua : a ≤ 151436/100000 := by linarith [k.au]
  have lb : 106545/100000 ≤ b := by linarith [k.bl]
  have ub : b ≤ 106547/100000 := by linarith [k.bu]
  refine ⟨lo,hi,by gcongr,by gcongr,by gcongr,by gcongr,?_,?_,?_,?_⟩
  · rw [exp_rate]
    refine mul_le_mul (by linarith [k.el]) ?_ (by positivity) (exp_pos _).le
    linarith [add_one_le_exp (a*(t-1)),mul_le_mul_of_nonneg_right la s]
  · rw [exp_rate]
    refine mul_le_mul k.eu ?_ (exp_pos _).le (by norm_num)
    exact (exp_le_exp.mpr (mul_le_mul_of_nonneg_right ua s)).trans (exp_chord_left lo hi)
  · rw [exp_rate]
    refine mul_le_mul k.fl ?_ (by positivity) (exp_pos _).le
    linarith [add_one_le_exp (b*(t-1)),mul_le_mul_of_nonneg_right lb s]
  · rw [exp_rate]
    refine mul_le_mul k.fu ?_ (exp_pos _).le (by norm_num)
    exact (exp_le_exp.mpr (mul_le_mul_of_nonneg_right ub s)).trans (exp_chord_right lo hi)

def slopeA (a b : ℝ) := sinh a * cosh b + 1 - exp a

lemma slope_eq (a b : ℝ) : slopeA a b =
    1 + (exp a*(cosh b-2) - exp (-a)*cosh b)/2 := by
  rw [slopeA,sinh_eq]
  ring

lemma Strip.slope_bounds (s : Strip a b t) :
    -1/4 ≤ slopeA a b ∧ slopeA a b ≤ 3/10 ∧
    1/2 ≤ slopeA b a ∧ slopeA b a ≤ 7/4 := by
  have ca := cosh_bounds (by norm_num) s.loE s.hiE
  have cb := cosh_bounds (by norm_num) s.loF s.hiF
  have al : 236/100 ≤ cosh a := by linarith [ca.1]
  have au : cosh a ≤ 267/100 := by linarith [ca.2]
  have bl : 16/10 ≤ cosh b := by linarith [cb.1]
  have bu : cosh b ≤ 175/100 := by linarith [cb.2]
  have el : 19/100 ≤ exp (-a) := by
    rw [exp_neg,le_inv_comm₀ (by norm_num) (exp_pos _)]
    linarith [s.hiE]
  have eu : exp (-a) ≤ 23/100 := by
    rw [exp_neg,inv_le_comm₀ (exp_pos _) (by norm_num)]
    linarith [s.loE]
  have fl : 31/100 ≤ exp (-b) := by
    rw [exp_neg,le_inv_comm₀ (by norm_num) (exp_pos _)]
    linarith [s.hiF]
  have fu : exp (-b) ≤ 35/100 := by
    rw [exp_neg,inv_le_comm₀ (exp_pos _) (by norm_num)]
    linarith [s.loF]
  rw [slope_eq,slope_eq]
  have u := mul_le_mul s.hiE (sub_le_sub_left bl 2) (by linarith) (by norm_num)
  have v := mul_le_mul s.loE (sub_le_sub_left bu 2) (by norm_num) (exp_pos _).le
  have r := mul_le_mul s.hiF (sub_le_sub_right au 2) (by linarith) (by norm_num)
  have q := mul_nonneg (exp_pos b).le (show 0 ≤ cosh a - 2 by linarith)
  refine ⟨?_,?_,?_,?_⟩
  · linarith [mul_le_mul eu bu (cosh_pos _).le (by norm_num)]
  · linarith [mul_le_mul el bl (by norm_num) (exp_pos _).le]
  · linarith [mul_le_mul fu au (cosh_pos _).le (by norm_num)]
  · linarith [mul_le_mul fl al (by norm_num) (exp_pos _).le]

def gapSlope (a b t : ℝ) := a*slopeA (a*t) (b*t) + b*slopeA (b*t) (a*t)

lemma deriv_gap (a b t : ℝ) :
    HasDerivAt (fun s => gap (a*s) (b*s)) (gapSlope a b t) t := by
  have ha : HasDerivAt (fun s => a*s) a t := by simpa using (hasDerivAt_id' t).const_mul a
  have hb : HasDerivAt (fun s => b*s) b t := by simpa using (hasDerivAt_id' t).const_mul b
  have h := ((((ha.cosh.mul hb.cosh).add_const 1).add (ha.add hb)).sub ha.exp).sub hb.exp
  unfold gap gapSlope slopeA
  convert h using 1
  ring

lemma gapSlope_bound (h : Critical a b) (lo : 1 ≤ t) (hi : t ≤ 43/40) :
    0 ≤ gapSlope a b t ∧ gapSlope a b t ≤ 5/2 := by
  have k := critical_box h
  obtain ⟨l,u,v,w⟩ := (ray_strip h lo hi).slope_bounds
  have pa := h.pos.trans_le h.ord
  rw [gapSlope]
  constructor
  · linarith [mul_le_mul_of_nonneg_left l pa.le,mul_le_mul_of_nonneg_left v h.pos.le,k.au,k.bl]
  · linarith [mul_le_mul_of_nonneg_left u pa.le,mul_le_mul_of_nonneg_left w h.pos.le,k.au,k.bu]

lemma ray_gap (h : Critical a b) (lo : 1 ≤ t) (hi : t ≤ 43/40) :
    0 ≤ gap (a*t) (b*t) ∧ gap (a*t) (b*t) ≤ 5/2*(t-1) := by
  have q := compare_values lo (f := fun s => gap (a*s) (b*s)) (g := gapSlope a b)
    (fun s _ => deriv_gap a b s)
    (fun s hs => (gapSlope_bound h hs.1.le (hs.2.le.trans hi)).1)
  have p := compare_values lo (f := fun s => 5/2*s-gap (a*s) (b*s))
    (g := fun s => 5/2 - gapSlope a b s)
    (fun s _ => by convert ((hasDerivAt_id' s).const_mul (5/2:ℝ)).sub (deriv_gap a b s) using 1; ring)
    (fun s hs => sub_nonneg.mpr (gapSlope_bound h hs.1.le (hs.2.le.trans hi)).2)
  simp only [mul_one,h.parity] at p q
  exact ⟨q,by linarith⟩

lemma ray_pair (h : Critical a b) (lo : 1 ≤ t) : 5/2*(t-1) ≤ D (a*t) (b*t) := by
  have e : D (a*t) (b*t) = (exp (b*(t-1))-1) * ((a+b)^2/2)*t^2 := by
    rw [D_eq,exp_rate,← add_mul,mul_pow,mul_pow,h.pair]
    ring
  have k := critical_box h
  have u : t-1 ≤ exp (b*(t-1))-1 := by
    linarith [add_one_le_exp (b*(t-1)),
      mul_le_mul_of_nonneg_right k.bl (sub_nonneg.mpr lo)]
  have w : 5/2 ≤ (a+b)^2/2 := by nlinarith [k.al,k.bl]
  rw [e]
  exact le_trans (by rw [mul_comm]) ((mul_le_mul u w (by norm_num) (by linarith)).trans
    (le_mul_of_one_le_right (mul_nonneg (by linarith) (by positivity)) (one_le_pow₀ lo)))

theorem ray_band (h : Critical a b) (lo : 1 ≤ t) (hi : t ≤ 43/40) :
    Band (a*t) (b*t) t := by
  have q := ray_gap h lo hi
  have p := ray_pair h lo
  refine ⟨ray_strip h lo hi,by linarith,q.1,by linarith [q.2],?_⟩
  exact max_le (by norm_num) (by linarith [q.2])

end Minimum
end FinitePoissonSplitting
