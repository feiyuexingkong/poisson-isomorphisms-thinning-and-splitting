module

public import Obstructions

@[expose] public section

open MeasureTheory Set Filter Real
noncomputable section
namespace FinitePoissonSplitting

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {ν : ℕ → Measure X} [∀ i, IsProbabilityMeasure (ν i)]
  {N : X → ℕ} {A B : X → X} {a b : ℝ}

/-! ## Comparing the two obstructions away from their common zero -/

def gap (a b : ℝ) := cosh a * cosh b + 1 + (a+b) - exp a - exp b

/-- Properties of the point at which the two obstructions are tight.
Existence and the numerical enclosure are separate from this comparison. -/
structure Critical (a b : ℝ) : Prop where
  pos : 0 < b
  ord : b ≤ a
  small : a+b < 3
  large : 2 ≤ cosh a
  pair : (a+b)^2 = exp b * a^2
  parity : gap a b = 0

variable {u v : ℝ}

lemma Critical.half (p : Critical u v) :
    u+v = exp (v/2) * u := by
  have h := p.pos.trans_le p.ord
  have z : (exp (v/2) * u)^2 = (u+v)^2 := by
    rw [mul_pow, ← exp_natCast_mul, p.pair]
    norm_num
    ring_nf
    simp
  have e : 0 < exp (v/2) * u := by positivity
  nlinarith [p.pos]

lemma half_pair (ha : 0 < a) (hb : 0 < b) (pair : (a+b)^2 ≤ exp b * a^2) :
    a+b ≤ exp (b/2)*a := by
  have e : 0 < exp (b/2)*a := by positivity
  have z : (exp (b/2) * a)^2 = exp b * a^2 := by
    rw [mul_pow, ← exp_natCast_mul]
    norm_num
    ring_nf
    simp
  nlinarith

lemma clipped {x y : ℝ} (ex : x+y ≤ exp (y/2) * x) :
    y ≤ (x+y) * (1 - exp (-(y/2))) := by
  have k := mul_le_mul_of_nonneg_left ex (exp_pos (-(y/2))).le
  rw [← mul_assoc, ← exp_add, neg_add_cancel, exp_zero] at k
  linarith

lemma Critical.compare (p : Critical u v) (ha : 0 < a) (hb : 0 < b)
    (pair : (a+b)^2 ≤ exp b * a^2) (total : a+b ≤ u+v) :
    b ≤ v ∧ u ≤ a := by
  have hv := p.pos
  have hu := hv.trans_le p.ord
  have half := half_pair ha hb pair
  have bound : b ≤ v := by
    by_contra! lt
    have de := strictConvexOn_exp.secant_strict_mono
      (a := 0) (x := -(b/2)) (y := -(v/2)) (mem_univ _) (mem_univ _) (mem_univ _)
      (by linarith) (by linarith) (by linarith)
    simp only [sub_zero, exp_zero] at de
    rw [div_neg, div_neg, neg_lt_neg_iff] at de
    have d := (div_lt_div_iff₀ (by positivity) (by positivity)).mp de
    have key : (1-exp (-(b/2))) * v < (1-exp (-(v/2))) * b := by linarith
    have h1 := mul_le_mul_of_nonneg_right total
      (sub_nonneg.mpr (exp_lt_one_iff.mpr (show -(b/2) < 0 by linarith)).le)
    have h2 : (u+v)*exp (-(v/2)) = u := by
      rw [p.half, mul_right_comm, ← exp_add, add_neg_cancel, exp_zero, one_mul]
    have h3 := mul_le_mul_of_nonneg_right ((clipped half).trans h1) hv.le
    have h4 := mul_lt_mul_of_pos_left key (show 0 < u+v by positivity)
    linarith [congrArg (fun z => z*b) h2]
  refine ⟨bound, ?_⟩
  rcases bound.eq_or_lt with eq|lt
  · subst b
    have d := p.half
    have g : 1 < exp (v/2) := Real.one_lt_exp_iff.mpr (by positivity)
    by_contra! fail
    nlinarith [mul_pos (sub_pos.mpr g) (sub_pos.mpr fail)]
  · have de := strictConvexOn_exp.secant_strict_mono
      (a := 0) (x := b/2) (y := v/2) (mem_univ _) (mem_univ _) (mem_univ _)
      (by linarith) (by linarith) (by linarith)
    simp only [sub_zero, exp_zero] at de
    have d := (div_lt_div_iff₀ (by positivity) (by positivity)).mp de
    have key : (exp (b/2)-1)*v < (exp (v/2)-1)*b := by linarith
    by_contra! fail
    have pos : 0 < (exp (b/2)-1)*v := by
      exact mul_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))) hv
    have h1 := mul_lt_mul_of_pos_left fail pos
    have h2 := mul_lt_mul_of_pos_right key hu
    have h3 := mul_le_mul_of_nonneg_right half hv.le
    linarith [congrArg (fun z => z*b) p.half]

lemma sinh_small {t : ℝ} (h : 0 ≤ t) : 0 ≤ sinh t ∧ sinh t ≤ exp t - 1 := by
  have e : exp (-t) ≤ exp t := exp_le_exp.mpr (by linarith)
  rw [sinh_eq]
  constructor
  · linarith
  · linarith [add_one_le_exp t, add_one_le_exp (-t)]

lemma balance_gap {t : ℝ} (ht : 0 ≤ t) (hb : 0 < b) (hu : b ≤ u) :
    gap (u+t) b ≤ gap u (b+t) := by
  have st := sinh_small ht
  have sd := sinh_small (sub_nonneg.mpr hu)
  have ub : sinh (u-b) ≤ exp u - exp b := by
    have e : exp (u-b) * exp b = exp u := by rw [← exp_add, sub_add_cancel]
    have e1 : 1 ≤ exp b := Real.one_le_exp_iff.mpr hb.le
    have e2 : 0 ≤ exp (u-b) - 1 := by linarith [sd.1, sd.2]
    linarith [sd.2, mul_nonneg e2 (sub_nonneg.mpr e1)]
  have pr := mul_le_mul st.2 ub sd.1 (le_trans st.1 st.2)
  rw [sinh_sub] at pr
  unfold gap
  rw [cosh_add, cosh_add, exp_add, exp_add]
  linarith

lemma gap_incr (hb : 0 < b) (hbv : b < v) (hu : 2 ≤ cosh u) : gap u b < gap u v := by
  have hcos : cosh b ≤ cosh v := by
    have e := cosh_add b (v-b)
    rw [show b+(v-b) = v by ring] at e
    have m : 1 ≤ cosh (v-b) := by
      rw [cosh_eq]
      linarith [add_one_le_exp (v-b), add_one_le_exp (-(v-b))]
    have p := mul_nonneg (sinh_small hb.le).1 (sinh_small (sub_nonneg.mpr hbv.le)).1
    nlinarith [cosh_pos b]
  have k : exp (-b) + b < exp (-v) + v := by
    have e := mul_lt_mul_of_pos_left (Real.add_one_lt_exp (show b-v ≠ 0 by linarith))
      (exp_pos (-b))
    rw [← exp_add, show -b+(b-v) = -v by ring] at e
    have f : exp (-b) < 1 := exp_lt_one_iff.mpr (by linarith)
    nlinarith [mul_neg_of_neg_of_pos (show b-v < 0 by linarith) (sub_pos.mpr f)]
  unfold gap
  nlinarith [cosh_eq b, cosh_eq v, mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hcos)]

/-- Among ordered pairs satisfying the two short-input inequalities, the
common zero is the unique minimizer. No numerical root is assumed exact. -/
theorem Critical.minimizes (p : Critical u v) (ha : 0 < a) (hb : 0 < b)
    (pair : (a+b)^2 ≤ exp b * a^2) (par : 0 ≤ gap a b) (total : a+b ≤ u+v) :
    a = u ∧ b = v := by
  obtain ⟨bv, ua⟩ := p.compare ha hb pair total
  have bu := bv.trans p.ord
  have comp := balance_gap (sub_nonneg.mpr ua) hb bu
  rw [show u+(a-u) = a by ring] at comp
  have eq : b+(a-u) = v := by
    refine le_antisymm (by linarith) (le_of_not_gt fun lt => ?_)
    have k := gap_incr (show 0 < b+(a-u) by linarith) lt p.large
    linarith [p.parity]
  by_cases lt : b < v
  · have lt1 : 0 < a-u := by linarith
    have lt2 : b < u := lt.trans_le p.ord
    have st := sinh_small lt1.le
    have sd := sinh_small (sub_pos.mpr lt2).le
    have ub : sinh (u-b) < exp u - exp b := by
      have e : exp (u-b) * exp b = exp u := by rw [← exp_add, sub_add_cancel]
      have e1 : 1 < exp b := Real.one_lt_exp_iff.mpr hb
      have e2 : 0 < exp (u-b) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (sub_pos.mpr lt2))
      linarith [sd.2, mul_pos e2 (sub_pos.mpr e1)]
    have key := mul_lt_mul_of_pos_left ub (sub_pos.mpr (Real.one_lt_exp_iff.mpr lt1))
    have low := mul_le_mul_of_nonneg_right st.2 sd.1
    rw [sinh_sub u b] at key low
    have strict : gap (u+(a-u)) b < gap u (b+(a-u)) := by
      unfold gap
      rw [cosh_add, cosh_add, exp_add, exp_add]
      linarith
    rw [eq, p.parity, show u+(a-u) = a by ring] at strict
    linarith
  · exact ⟨by linarith, by linarith⟩

/-- A lower bound and uniqueness for any measurable deterministic split. -/
theorem Split.least (h : Split μ ν N A B a b) (ord : b ≤ a) (p : Critical u v) :
    u+v ≤ a+b ∧ (a+b = u+v → a = u ∧ b = v) := by
  have eq (t : a+b ≤ u+v) : a = u ∧ b = v := by
    have z := h.short_obstructions ord (t.trans_lt p.small)
    exact p.minimizes h.ma h.mb z.1 (by unfold gap; linarith [z.2]) t
  refine ⟨le_of_not_gt fun t => ?_, fun e => eq e.le⟩
  obtain ⟨rfl, rfl⟩ := eq t.le
  exact t.false

end FinitePoissonSplitting
