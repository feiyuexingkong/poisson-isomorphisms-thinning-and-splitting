module

public import Pivot

@[expose] public section

/-! # Conditions on a ramp moving the long side of a Poisson count table -/
open MeasureTheory Set Filter Function Real PoissonGroups
open scoped Topology
noncomputable section
namespace FinitePoissonSplitting
namespace Completion


variable {a b t ε : ℝ} {s : ℕ → ℝ}

structure Profile (a ε : ℝ) (s : ℕ → ℝ) : Prop where
  sum : HasSum (fun i => mass a i * s i) 0
  zero : ∀ i, i ≤ 4 → s i = 0
  low : ∀ i, -1 ≤ s i
  high : ∀ i, s i ≤ 1+ε
  growth : ∀ i, s i ≤ (1+ε) * (i:ℝ) / a
  tail : ∀ i : ℕ, a ≤ (i:ℝ) + 1 → s i = -1
  step : ∀ i, s i - a/((i:ℝ)+1) * s (i+1) ≤ ε

def current (a : ℝ) (s : ℕ → ℝ) (i : ℕ) := expTerm a i * s i

def tilt (a t : ℝ) (s : ℕ → ℝ) := transfer (current a s) (pivot t)

lemma Profile.current_sum (h : Profile a ε s) : HasSum (current a s) 0 := by
  have w := h.sum.mul_left (exp a)
  rw [mul_zero] at w
  refine w.congr_fun fun i => ?_
  rw [current,mass_eq,← mul_assoc,← mul_assoc,← exp_add,add_neg_cancel,exp_zero,one_mul]

lemma Profile.current_low (h : Profile a ε s) {i : ℕ} (hi : i ≤ 4) : current a s i = 0 := by
  rw [current,h.zero i hi,mul_zero]

lemma Profile.tilt_zero (h : Profile a ε s) {i : ℕ} (hi : i ≤ 3) (j : ℕ) :
    tilt a t s i j = 0 := by
  cases j <;> simp [tilt,transfer,h.current_low (show i ≤ 4 by omega),
    h.current_low (show i+1 ≤ 4 by omega)]

lemma Profile.next (h : Profile a ε s) (ha : 0 < a) (i : ℕ) :
    a/((i:ℝ)+1)*s (i+1) ≤ 1+ε := by
  have u := h.growth (i+1)
  push_cast at u
  exact (mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ a/((i:ℝ)+1))).trans_eq
    (by field_simp)

lemma current_next (a : ℝ) (s : ℕ → ℝ) (i : ℕ) :
    current a s (i+1) = expTerm a i * (a/((i:ℝ)+1) * s (i+1)) := by
  rw [current]
  field_simp
  linear_combination s (i+1) * expTerm_succ a i

lemma Distance.afford (h : Distance t b ε) {u v : ℝ} (l : -1 ≤ u)
    (r : u ≤ 1+ε) (w : v ≤ 1+ε) (g : u-v ≤ ε) (j : ℕ) :
    0 ≤ expTerm b (j+1) + u * pivot t (j+1) - v * pivot t j := by
  cases j with
  | zero =>
    rw [expTerm_one,pivot,pivot]
    nlinarith [h.gap,mul_pos h.pos h.root.pos,h.root.bounds.1]
  | succ j =>
    obtain ⟨first,last⟩ := pivot_load h.root j
    have e : |u| ≤ 1+ε := abs_le.mpr ⟨by linarith [h.pos],r⟩
    have p := mul_le_mul e first (abs_nonneg _) (by linarith [h.pos])
    rw [← abs_mul] at p
    have c := mul_le_mul_of_nonpos_right g (pivot_neg h.root j)
    have d := mul_le_mul_of_nonneg_left (abs_le.mp last).1 h.pos.le
    linarith [h.room (j+1),(abs_le.mp p).1]

lemma Profile.tilt_nonneg (h : Profile a ε s) (ha : 0 < a) (w : Distance t b ε)
    (i j : ℕ) : 0 ≤ expTerm a i * expTerm b j + tilt a t s i j := by
  have p := (expTerm_pos ha i).le
  cases j with
  | zero =>
    rw [tilt,transfer,pivot,current,expTerm_zero]
    nlinarith [h.low i]
  | succ j =>
    rw [tilt,transfer,current_next,current]
    have e := mul_nonneg p (w.afford (h.low i) (h.high i) (h.next ha i) (h.step i) j)
    linarith

end Completion
end FinitePoissonSplitting
