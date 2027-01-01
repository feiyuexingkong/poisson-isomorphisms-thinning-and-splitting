module

public import PhaseMargins

@[expose] public section

/-! # Forcing and excluding feasibility at prescribed phases -/
open MeasureTheory Set Filter Function Real
open scoped Topology
noncomputable section
namespace FinitePoissonSplitting
namespace Oscillation


variable {t a b u v w z β d k : ℝ} {f : ℝ → ℝ}

structure Tests (u v w z β a b d : ℝ) : Prop where
  below : d ≤ u → Feasible a b
  above : z ≤ d → ¬Feasible a b
  onset : d ≤ w → phase a b = 0 → Feasible a b
  offset : v ≤ d → phase a b = β → ¬Feasible a b

lemma Margins.tests (h : Margins u v w z β b k (6409/a))
    (ha : 1000000000 ≤ a) (hb : 0 < b) (ub : b ≤ 13/10)
    (crit : Feasible a b ↔ 0 ≤ V a b)
    (e : thresholdFn b*normalizer a = -(d*k)) : Tests u v w z β a b d := by
  have pa : 0 < a := by linarith
  have pn := normalizer_pos pa
  have pos : 0 ≤ V a b * normalizer a ↔ 0 ≤ V a b := by
    constructor
    · intro h'
      by_contra! n
      exact (mul_neg_of_neg_of_pos n pn).not_ge h'
    exact fun v' => mul_nonneg v' pn.le
  have q := abs_le.mp (V_expansion ha hb ub)
  rw [sub_mul,e] at q
  obtain ⟨l,r⟩ := phase_range pa hb
  have bnd : (1+b)/3 ≤ saw a b ∧ saw a b ≤ (7-2*b)/3 := by
    unfold saw
    constructor <;> nlinarith
  constructor
  · intro le
    apply crit.mpr
    apply pos.mp
    linarith [mul_le_mul_of_nonneg_right le h.pos.le,h.below]
  · intro le p
    have := pos.mpr (crit.mp p)
    linarith [mul_le_mul_of_nonneg_right le h.pos.le,h.above]
  · intro le s
    apply crit.mpr
    apply pos.mp
    rw [saw,s] at q
    linarith [mul_le_mul_of_nonneg_right le h.pos.le,h.onset]
  · intro le s p
    have := pos.mpr (crit.mp p)
    rw [saw,s] at q
    linarith [mul_le_mul_of_nonneg_right le h.pos.le,h.offset]

structure UniformTests (f : ℝ → ℝ) (t u v w z β η A : ℝ) : Prop where
  init : 1000000000 ≤ A
  radius : 0 < η
  near : 1 ≤ t-η
  low : 0 < β
  high : β < 1
  crit : ∀ a ≥ A, ∀ b ∈ Icc (t-η) t, Feasible a b ↔ 0 ≤ V a b
  test : ∀ a ≥ A, ∀ b ∈ Icc (t-η) t, ∀ d, d*f b = (t-b)*√a → Tests u v w z β a b d


lemma Bands.uniform (h : Bands t u v w z) (p : ThresholdRoot t)
    (hf : ContinuousAt f t) (ef : f t = 1) :
    ∃ β η A, UniformTests f t u v w z β η A := by
  obtain ⟨β,l,r,hβ⟩ := h.pick
  obtain ⟨ε,pe,g⟩ := Metric.eventually_nhds_iff.mp (hβ.around hf ef)
  obtain ⟨η,d,hη⟩ := exists_between (lt_min pe (show 0 < t-1 by linarith [p.bounds.1]))
  obtain ⟨eη,iη⟩ := lt_min_iff.mp hη
  obtain ⟨M,_,wM⟩ := limit_iff uniformInterval
  let A := max (max 1000000000 M) (6410/ε)
  have im : 1000000000 ≤ A := le_trans (le_max_left ..) (le_max_left ..)
  have crit (a : ℝ) (ha : A ≤ a) (b : ℝ) (hb : b ∈ Icc (t-η) t) :
      Feasible a b ↔ 0 ≤ V a b :=
    wM a (le_trans (le_max_right ..) ((le_max_left ..).trans ha))
      b (by linarith [hb.1]) (by linarith [hb.2,p.bounds.2])
  refine ⟨β,η,A,im,d,by linarith,l,r,crit,?_⟩
  intro a ha b hb d' eq
  obtain ⟨x,hx,ex⟩ := linearize p hb.2 a
  have pa : 0 < a := by linarith
  have e : 6409/a < ε := by
    have q : 6410/ε ≤ a := (le_max_right ..).trans ha
    rw [div_le_iff₀ pe] at q
    rw [div_lt_iff₀ pa]
    linarith
  have dist' : dist (b,x,6409/a) (t,t,(0:ℝ)) < ε := by
    simp only [Prod.dist_eq,max_lt_iff,Real.dist_eq,sub_zero,abs_lt]
    have v : 0 < 6409/a := by positivity
    obtain ⟨lb,ub⟩ := hb
    obtain ⟨lx,ux⟩ := hx
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,by linarith,e⟩
  have m : Margins u v w z β b (f b*factor x) (6409/a) := g dist'
  apply m.tests (im.trans ha) (by linarith [hb.1]) (by linarith [p.bounds.2,hb.2]) (crit a ha b hb)
  rw [ex,← eq]
  ring

end Oscillation
end FinitePoissonSplitting
