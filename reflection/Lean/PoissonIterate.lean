module

public import PoissonStep
public import PoissonEscape

@[expose] public section

/-! # The corrected product at every deterministic number of arrivals -/
open MeasureTheory Set Filter Function
open scoped ENNReal Topology
noncomputable section
namespace RenewalSymmetry.Poisson

open Hazard


variable {g : ℝ → ℝ} {a T : ℝ}

def weighted (a T : ℝ) (g : ℝ → ℝ) (n : ℕ) (u : ℝ) (x : ℕ → ℝ) :=
  product (fun t => g (u+t)) x n * future a T g (u + running x n)

lemma weighted_meas (ha : 0 < a) (mg : Measurable g) (hg : ∀ t, g t ∈ Icc 0 1)
    (T : ℝ) (n : ℕ) :
    Measurable (uncurry (weighted a T g n)) := by
  have h := future_meas ha mg hg T
  unfold uncurry weighted product
  fun_prop

lemma weighted_bounds (ha : 0 < a) (hg : ∀ t, g t ∈ Icc 0 1)
    (tail : ∀ t, T < t → g t = 1) (n : ℕ) (u : ℝ) (x : ℕ → ℝ) :
    weighted a T g n u x ∈ Icc 0 1 :=
  bounded_mul ⟨product_nonneg (g := fun t => g (u+t)) (fun _ => hg _) x n,
    product_le (fun _ => hg _) x n⟩ (future_bounds ha hg tail _)

lemma weighted_succ (a T : ℝ) (g : ℝ → ℝ) (n : ℕ) (u : ℝ) (x : ℕ → ℝ) :
    weighted a T g (n+1) u x =
      g (u+x 0) * weighted a T g n (u+x 0) (tail x) := by
  simp only [weighted,product,Finset.prod_range_succ',arrival_succ,arrival_zero,
    running_succ,add_assoc]
  ring

/-- The future factor pays for all arrivals after the first n. This
avoids postulating any uniqueness property of the renewal equation. -/
theorem weighted_expectation (ha : 0 < a) (hT : 0 ≤ T) (mg : Measurable g)
    (hg : ∀ t, g t ∈ Icc 0 1) (tg : ∀ t, T < t → g t = 1)
    (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    (∫ x, weighted a T g n u x ∂waits (exponential a)) = future a T g u := by
  let := exponential_probability ha
  induction n generalizing u with
  | zero =>
    simp [weighted,product,running,waits]
  | succ n ih =>
    let f := fun p : ℝ × (ℕ → ℝ) => g (u+p.1) * weighted a T g n (u+p.1) p.2
    have z : Measurable (fun p : ℝ × (ℕ → ℝ) => u+p.1) :=
      measurable_const.add measurable_fst
    have m : Measurable f := (mg.comp z).mul
      ((weighted_meas ha mg hg T n).comp (z.prodMk measurable_snd))
    have b : ∀ p, f p ∈ Icc 0 1 :=
      fun p => bounded_mul (hg _) (weighted_bounds ha hg tg n _ _)
    have d := head_tail (exponential a)
    have e : weighted a T g (n+1) u = f ∘ headTail := funext (weighted_succ a T g n u)
    rw [e]
    calc
      _ = ∫ p, f p ∂(waits (exponential a)).map headTail :=
        (integral_map d.measurable.aemeasurable m.aestronglyMeasurable).symm
      _ = ∫ y, g (u+y) * future a T g (u+y) ∂exponential a := by
        rw [d.map_eq,integral_prod _ (bounded_meas_integrable m b)]
        apply integral_congr_ae
        filter_upwards [exponential_positive ha] with y hy
        change (∫ x, g (u+y) * weighted a T g n (u+y) x ∂waits (exponential a)) = _
        rw [integral_const_mul,ih (add_nonneg hu hy.le)]
      _ = _ := renewal_step ha hT mg hg tg hu

end RenewalSymmetry.Poisson
