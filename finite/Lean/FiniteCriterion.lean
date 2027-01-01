module

public import PoissonTails

@[expose] public section

/-!
# The finite one-point criterion (necessary direction)

The quantities in this file depend only on a and b. The finite-support and
strict-gap results do not require the existence of any partition.
-/
open MeasureTheory Real Filter Set
open scoped Topology
noncomputable section
namespace FinitePoissonSplitting

variable {a b : ℝ}

def delta (a b : ℝ) (i : ℕ) := poissonTail (a+b) (i+2) - poissonTail a i

def deficit (a b : ℝ) (d : ℕ) := max (-delta a b (cutoff a b + 1 + d)) 0

def V (a b : ℝ) := b * exp (-b) - ∑' d, deficit a b d

def D (a b : ℝ) :=
  let k := cutoff a b
  excess (a+b) k - excess a k - poissonTail (a+b) (k+1) -
    poissonTail (a+b) (k+2) + b * exp (-b)

theorem mass_shift_eventually (ha : 0 < a) (hb : 0 < b) :
    ∀ᶠ i : ℕ in atTop, mass a i < mass (a+b) (i+2) := by
  let r := (a+b)/a
  have hr : 1 < r := (one_lt_div ha).mpr (by linarith)
  have rp : 0 < r := zero_lt_one.trans hr
  have ra : a * r = a+b := by unfold r; field_simp
  have hn := (tendsto_pow_const_div_const_pow_of_one_lt 2 hr).eventually_lt_const
    (show 0 < exp (-b) * a^2 by positivity)
  filter_upwards [(tendsto_add_atTop_nat 2).eventually hn] with i hi
  have w : (i+1:ℝ) * (i+2) < exp (-b) * a^2 * r^(i+2) := by
    simp only [Nat.cast_add, Nat.cast_ofNat] at hi
    refine lt_of_le_of_lt ?_ ((div_lt_iff₀ (pow_pos rp _)).mp hi)
    nlinarith
  have t := mul_lt_mul_of_pos_left w (show 0 < exp (-a) * a^i by positivity)
  have e : exp (-a) * a^i * (exp (-b) * a^2 * r^(i+2)) =
      exp (-(a+b)) * (a+b)^(i+2) := by
    rw [neg_add, exp_add, ← ra, mul_pow, pow_add a i 2]
    ring
  rw [e] at t
  unfold mass
  rw [Nat.factorial_succ (i+1), Nat.factorial_succ i]
  push_cast
  field_simp
  linarith

theorem delta_eventually_pos (ha : 0 < a) (hb : 0 < b) :
    ∀ᶠ i : ℕ in atTop, 0 < delta a b i := by
  obtain ⟨m, hm⟩ := eventually_atTop.mp (mass_shift_eventually ha hb)
  filter_upwards [eventually_ge_atTop m] with i hi
  rw [delta, sub_pos, poissonTail, poissonTail]
  have lt (j : ℕ) : mass a (j+i) < mass (a+b) (j+(i+2)) := by
    rw [← Nat.add_assoc]
    exact hm _ (by omega)
  exact Summable.tsum_lt_tsum (fun j => (lt j).le) (lt 0)
    (mass_tail_summable a i) (mass_tail_summable (a+b) (i+2))

theorem deficit_finite (ha : 0 < a) (hb : 0 < b) :
    ∃ m, ∀ i ∉ Finset.range m, deficit a b i = 0 := by
  obtain ⟨m, hm⟩ := eventually_atTop.mp (delta_eventually_pos ha hb)
  refine ⟨m, fun i hi => ?_⟩
  rw [Finset.mem_range] at hi
  exact max_eq_right (neg_nonpos.mpr (hm _ (by omega)).le)

theorem deficit_summable (ha : 0 < a) (hb : 0 < b) : Summable (deficit a b) :=
  let ⟨_, h⟩ := deficit_finite ha hb
  summable_of_ne_finset_zero h

theorem V_finite (ha : 0 < a) (hb : 0 < b) :
    ∃ m, V a b = b * exp (-b) - ∑ i ∈ Finset.range m, deficit a b i := by
  obtain ⟨m, hm⟩ := deficit_finite ha hb
  exact ⟨m, by rw [V, tsum_eq_sum hm]⟩

theorem Split.V_nonneg {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {ν : ℕ → Measure X} [∀ i, IsProbabilityMeasure (ν i)]
    {N : X → ℕ} {A B : X → X} (h : Split μ ν N A B a b) :
    0 ≤ V a b := by
  have q : Counts μ N (a+b) := h.input.counts
  have v := h.one_point.2
  rw [V, sub_nonneg]
  simpa only [deficit, delta, neg_sub, h.outA.counts.poissonTail_eq (h.size.comp h.left),
    q.poissonTail_eq h.size] using v

theorem delta_hasSum (ha : 0 < a) (hb : 0 < b) :
    HasSum (fun i => delta a b (cutoff a b + 1 + i)) (D a b - b * exp (-b)) := by
  let k := cutoff a b
  have h := (poissonTail_hasSum (add_pos ha hb).le (k+2)).sub (poissonTail_hasSum ha.le k)
  have e : D a b - b * exp (-b) = excess (a+b) (k+2) - excess a k := by
    change excess (a+b) k - excess a k - poissonTail (a+b) (k+1) -
        poissonTail (a+b) (k+2) + b * exp (-b) - b * exp (-b) = _
    linarith [excess_diff (a+b) k, excess_diff (a+b) (k+1)]
  rw [e]
  refine h.congr_fun fun i => ?_
  rw [delta, show cutoff a b + 1 + i = i+k+1 by unfold k; omega,
    show i+k+1+2 = i+(k+2)+1 by omega]

/-- The continuous correction D exceeds V by the *positive* tail terms. -/
theorem D_sub_V (ha : 0 < a) (hb : 0 < b) :
    HasSum (fun i => max (delta a b (cutoff a b + 1 + i)) 0) (D a b - V a b) := by
  have h := (delta_hasSum ha hb).add (deficit_summable ha hb).hasSum
  rw [show D a b - V a b = D a b - b * exp (-b) + ∑' i, deficit a b i by unfold V; ring]
  refine h.congr_fun fun i => ?_
  rw [deficit, add_max, add_neg_cancel, add_zero, max_comm]

theorem V_lt_D (ha : 0 < a) (hb : 0 < b) : V a b < D a b := by
  obtain ⟨m, hm⟩ := eventually_atTop.mp (delta_eventually_pos ha hb)
  have h := D_sub_V ha hb
  rw [← sub_pos, ← h.tsum_eq]
  exact h.summable.tsum_pos (fun _ => le_max_right _ _) m
    ((hm _ (by omega)).trans_le (le_max_left _ _))

end FinitePoissonSplitting
