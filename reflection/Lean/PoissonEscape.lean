module

public import PoissonBase

@[expose] public section

/-! # A first independent wait and almost-sure escape past each finite horizon -/
open MeasureTheory Set Filter Function
open scoped ENNReal Topology
noncomputable section
namespace RenewalSymmetry.Poisson

open Hazard


abbrev waits (μ : Measure ℝ) := Measure.infinitePi (fun _ : ℕ => μ)
def tail (x : ℕ → ℝ) := fun i : ℕ => x (1+i)
def headTail (x : ℕ → ℝ) := (x 0,tail x)

lemma head_tail (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    MeasurePreserving headTail (waits μ) (μ.prod (waits μ)) :=
  ((measurePreserving_eval (fun _ : Fin 1 => μ) 0).prod
    (MeasurePreserving.id (waits μ))).comp (Segment.split μ 1)

lemma running_succ (x : ℕ → ℝ) (n : ℕ) :
    running x (n+1) = x 0 + running (tail x) n := by
  rw [running,Finset.sum_range_succ',add_comm,running]
  simp only [tail,add_comm 1]

lemma arrival_succ (x : ℕ → ℝ) (n : ℕ) :
    arrival x (n+1) = x 0 + arrival (tail x) n := running_succ x (n+1)

@[simp] lemma arrival_zero (x : ℕ → ℝ) : arrival x 0 = x 0 := by simp [arrival]

variable {a T : ℝ}

/-- An infinite iid sequence cannot avoid a set of positive mass. -/
lemma eventually_large (ha : 0 < a) (hT : 0 ≤ T) :
    ∀ᵐ x ∂waits (exponential a), ∃ n, T < x n := by
  let μ := exponential a
  let := exponential_probability ha
  let A : Set (ℕ → ℝ) := {x | ∀ n, x n ≤ T}
  have m : MeasurableSet A := by
    rw [show A = ⋂ n : ℕ, (fun x : ℕ → ℝ => x n) ⁻¹' Iic T by ext x;simp [A]]
    exact MeasurableSet.iInter fun i => measurable_pi_apply i measurableSet_Iic
  have h : waits μ A = μ (Iic T) * waits μ A := by
    have e : A = headTail ⁻¹' (Iic T ×ˢ A) := by
      ext x
      change (∀ n, x n ≤ T) ↔ x 0 ≤ T ∧ ∀ n, x (1+n) ≤ T
      refine ⟨fun t => ⟨t 0,fun _ => t _⟩,?_⟩
      rintro ⟨p,q⟩ (_|n)
      · exact p
      simpa [Nat.add_comm] using q n
    exact (congrArg (waits μ) e).trans (((head_tail μ).measure_preimage
      (measurableSet_Iic.prod m).nullMeasurableSet).trans (Measure.prod_prod _ _))
  have small : μ (Iic T) < 1 := by
    rw [show μ = exponential a from rfl,exponential_cdf ha hT]
    exact (ENNReal.ofReal_lt_one).mpr (sub_lt_self _ (Real.exp_pos _))
  have z : waits μ A = 0 := by
    by_contra bad
    have e := ENNReal.mul_lt_mul_left bad (measure_ne_top _ _) small
    rw [one_mul,← h] at e
    exact e.false
  rw [ae_iff]
  simp only [not_exists,not_lt]
  exact z

lemma escape (ha : 0 < a) (hT : 0 ≤ T) :
    ∀ᵐ x ∂waits (exponential a), ∀ᶠ n in atTop, T < running x n := by
  let := exponential_probability ha
  have pos : ∀ᵐ x ∂waits (exponential a), ∀ i, 0 < x i := by
    rw [ae_all_iff]
    intro i
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ => exponential a) i).quasiMeasurePreserving.ae
      (exponential_positive ha)
  filter_upwards [pos,eventually_large ha hT] with x px q
  obtain ⟨i,hi⟩ := q
  filter_upwards [eventually_gt_atTop i] with n hn
  exact hi.trans_le (Finset.single_le_sum (f := x) (fun j _ => (px j).le)
    (Finset.mem_range.mpr hn))

end RenewalSymmetry.Poisson
