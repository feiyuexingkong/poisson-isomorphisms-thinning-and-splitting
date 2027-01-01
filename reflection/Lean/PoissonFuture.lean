module

public import PoissonPrimitive

@[expose] public section

/-! # Harmonic candidate for the exponential renewal equation -/
open MeasureTheory Set Filter Function
open scoped ENNReal Topology
noncomputable section
namespace RenewalSymmetry.Poisson

open Hazard


def future (a T : ℝ) (g : ℝ → ℝ) (u : ℝ) := Real.exp (-a * ∫ t in u..T, 1-g t)

variable {g : ℝ → ℝ} {a T : ℝ}

lemma future_tail (tail : ∀ t, T < t → g t = 1) {u : ℝ} (hu : T ≤ u) (a : ℝ) :
    future a T g u = 1 := by
  have z : (∫ t in T..u, 1-g t) = 0 := by
    rw [intervalIntegral.integral_of_le hu]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro t ht
    rw [tail t ht.1,sub_self]
  rw [future,intervalIntegral.integral_symm,z,neg_zero,mul_zero,Real.exp_zero]

lemma future_bounds (ha : 0 < a) (hg : ∀ t, g t ∈ Icc 0 1)
    (tail : ∀ t, T < t → g t = 1) (u : ℝ) : future a T g u ∈ Icc 0 1 := by
  refine ⟨(Real.exp_pos _).le,?_⟩
  rcases le_total T u with h|h
  · exact (future_tail tail h a).le
  exact Real.exp_le_one_iff.mpr <| mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le)
    (intervalIntegral.integral_nonneg_of_forall h (fun t => sub_nonneg.mpr (hg t).2))

lemma missed_integral (mg : Measurable g) (hg : ∀ t, g t ∈ Icc 0 1) (u v : ℝ) :
    IntervalIntegrable (fun x => 1-g x) volume u v :=
  intervalIntegrable_const.sub (bounded_integral mg hg u v)

lemma future_meas (ha : 0 < a) (mg : Measurable g) (hg : ∀ t, g t ∈ Icc 0 1) (T : ℝ) :
    Measurable (future a T g) := by
  apply Monotone.measurable
  intro u v huv
  rw [future,future,Real.exp_le_exp]
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr ha.le)
  rw [← intervalIntegral.integral_add_adjacent_intervals (missed_integral mg hg u v)
    (missed_integral mg hg v T)]
  exact le_add_of_nonneg_left (intervalIntegral.integral_nonneg_of_forall huv
    (fun t => sub_nonneg.mpr (hg t).2))

lemma future_shift (mg : Measurable g) (hg : ∀ t, g t ∈ Icc 0 1) (a T u x : ℝ) :
    Real.exp (-a*x) * future a T g (u+x) =
      future a T g u * Real.exp (-a * ∫ t in (0:ℝ)..x, g (u+t)) := by
  have e : (∫ t in u..(u+x), 1-g t) = x - ∫ t in (0:ℝ)..x, g (u+t) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const (bounded_integral mg hg u (u+x)),
      intervalIntegral.integral_comp_add_left]
    simp
  rw [future,future,← Real.exp_add,← Real.exp_add,
    ← intervalIntegral.integral_add_adjacent_intervals (missed_integral mg hg u (u+x))
      (missed_integral mg hg (u+x) T),e]
  congr 1
  ring

end RenewalSymmetry.Poisson
