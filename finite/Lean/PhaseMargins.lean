module

public import OscillationScale

@[expose] public section

/-! # Uniform strict inequalities near the threshold -/
open MeasureTheory Set Filter Function Real
open scoped Topology
noncomputable section
namespace FinitePoissonSplitting
namespace Oscillation


variable {t b u v w z β : ℝ} {f : ℝ → ℝ}

structure Margins (u v w z β b k e : ℝ) : Prop where
  pos : 0 < k
  below : u*k + e < (1+b)/3
  above : (7-2*b)/3 + e < z*k
  onset : w*k + e < (7-2*b)/3
  offset : (7-2*b)/3 - (2-b)*β + e < v*k

lemma Bands.pick (h : Bands t u v w z) :
    ∃ β, 0 < β ∧ β < 1 ∧ Margins u v w z β t (factor t) 0 := by
  have d := factor_pos t
  have e : 0 < 3*factor t := by positivity
  have g := (lt_div_iff₀ e).mp h.lo
  have i := (div_lt_iff₀ e).mp h.lo'
  have j := (lt_div_iff₀ e).mp h.hi'
  have k := (div_lt_iff₀ e).mp h.hi
  have ev : ∀ᶠ y : ℝ in 𝓝 1, (7-2*t)/3 - (2-t)*y < v*factor t := by
    apply ContinuousAt.eventually_lt (f := fun y => (7-2*t)/3-(2-t)*y)
      (g := fun _ => v*factor t) (by fun_prop) (by fun_prop)
    linarith
  obtain ⟨r,pr,hq⟩ := Metric.eventually_nhds_iff.mp ev
  obtain ⟨β,l,r'⟩ := exists_between (max_lt (show 0 < (1:ℝ) by norm_num)
    (show 1-r < 1 by linarith))
  rw [max_lt_iff] at l
  have q := hq (y := β) (by rw [Real.dist_eq,abs_lt];constructor <;> linarith)
  exact ⟨β,l.1,r',d,by linarith,by linarith,by linarith,by linarith⟩

lemma Margins.around (h : Margins u v w z β t (factor t) 0)
    (hf : ContinuousAt f t) (ef : f t = 1) :
    ∀ᶠ y : ℝ × ℝ × ℝ in 𝓝 (t,t,0), Margins u v w z β y.1 (f y.1*factor y.2.1) y.2.2 := by
  let k (y : ℝ × ℝ × ℝ) := f y.1*factor y.2.1
  let q : ℝ × ℝ × ℝ := (t,t,0)
  have c : ContinuousAt k q :=
    (hf.comp_of_eq continuousAt_fst rfl).mul
      (factor_cont.continuousAt.comp (continuousAt_fst.comp continuousAt_snd))
  have eq : k q = factor t := by simp [k,q,ef]
  have a : ∀ᶠ y in 𝓝 q, 0 < k y :=
    continuousAt_const.eventually_lt c (by rw [eq];exact h.pos)
  have b : ∀ᶠ y in 𝓝 q, u*k y+y.2.2 < (1+y.1)/3 := by
    refine (ContinuousAt.eventually_lt (f := fun y => u*k y+y.2.2)
      (g := fun y => (1+y.1)/3) (by fun_prop) (by fun_prop) ?_)
    rw [eq]; exact h.below
  have d : ∀ᶠ y in 𝓝 q, (7-2*y.1)/3+y.2.2 < z*k y := by
    refine (ContinuousAt.eventually_lt (f := fun y => (7-2*y.1)/3+y.2.2)
      (g := fun y => z*k y) (by fun_prop) (by fun_prop) ?_)
    rw [eq]; exact h.above
  have m : ∀ᶠ y in 𝓝 q, w*k y+y.2.2 < (7-2*y.1)/3 := by
    refine (ContinuousAt.eventually_lt (f := fun y => w*k y+y.2.2)
      (g := fun y => (7-2*y.1)/3) (by fun_prop) (by fun_prop) ?_)
    rw [eq]; exact h.onset
  have n : ∀ᶠ y in 𝓝 q, (7-2*y.1)/3-(2-y.1)*β+y.2.2 < v*k y := by
    refine (ContinuousAt.eventually_lt (f := fun y => (7-2*y.1)/3-(2-y.1)*β+y.2.2)
      (g := fun y => v*k y) (by fun_prop) (by fun_prop) ?_)
    rw [eq]; exact h.offset
  filter_upwards [a,b,d,m,n] with y py by' dy my ny
  exact ⟨py,by',dy,my,ny⟩

end Oscillation
end FinitePoissonSplitting
