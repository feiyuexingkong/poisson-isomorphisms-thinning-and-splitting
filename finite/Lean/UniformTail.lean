module

public import CentralWindow
public import PoissonMedianUpper

@[expose] public section

/-! # Uniformity of the expected-excess approximation on every bounded interval -/
open Real Filter Set
noncomputable section
namespace FinitePoissonSplitting

variable {x a b M : ℝ} {k d : ℕ}

lemma tail_half_near (hx : 0 < x) (hd : 0 < (d:ℝ)) (hk : (d:ℝ)^2 + 1 ≤ k)
    (u : |x-k| ≤ M) : |poissonTail x k - 1/2| ≤ (M+1) * (exp 1 / d) := by
  have p : 0 < (k:ℝ) := by linarith [sq_nonneg (d:ℝ)]
  have c : |poissonTail k k - 1/2| ≤ exp 1 / d := by
    rw [abs_of_nonneg (sub_nonneg.mpr (poissonTail_half p le_rfl))]
    linarith [poissonTail_upper_half p,poissonTail_succ (k:ℝ) k,
      mass_uniform_bound p hd (show (d:ℝ)^2 ≤ k by linarith)]
  have e : |poissonTail x k - poissonTail k k| ≤ |x-k| * (exp 1 / d) := by
    cases k with
    | zero => simp at p
    | succ k =>
      have a : (d:ℝ)^2 ≤ k := by push_cast at hk; linarith
      exact deriv_bound (f := fun t => poissonTail t (k+1)) (f' := fun t => mass t k)
        (show x ∈ Icc (min x (↑(k+1 : ℕ))) (max x (↑(k+1 : ℕ))) from
          ⟨min_le_left ..,le_max_left ..⟩)
        ⟨min_le_right ..,le_max_right ..⟩ (fun t _ => poissonTail_deriv t k)
        (fun t ht => by
          have pt := (lt_min hx p).trans_le ht.1
          rw [abs_of_nonneg (mass_nonneg pt.le _)]
          exact mass_uniform_bound pt hd a)
  refine (abs_sub_le _ (poissonTail k k) _).trans ?_
  rw [add_mul,one_mul]
  exact add_le_add (e.trans (mul_le_mul_of_nonneg_right u (by positivity))) c

lemma D_uniform_bound (hd : 0 < (d:ℝ)) (ha : (d:ℝ)^2 + 2 ≤ a)
    (hb : 0 < b) (u : b ≤ M) :
    |D a b - thresholdFn b| ≤ (M+2) * ((M+4) * (exp 1 / d)) := by
  let k := cutoff a b
  have pa : 0 < a := by linarith [sq_nonneg (d:ℝ)]
  have m := hb.trans_le u
  have p : a < (k:ℝ)+1 := (cutoff_bounds pa hb).1
  have q : (k:ℝ) ≤ a+b := (cutoff_bounds pa hb).2
  have w : (d:ℝ)^2 + 1 ≤ k := by linarith
  let E := (M+4) * (exp 1 / d)
  have f (y : ℝ) (hy : y ∈ Icc a (a+b)) (i : ℕ) (mi : k ≤ i) (ma : i ≤ k+2) :
      |poissonTail y i - 1/2| ≤ E := by
    have l : (k:ℝ) ≤ i := by exact_mod_cast mi
    have r : (i:ℝ) ≤ k+2 := by exact_mod_cast ma
    exact tail_half_near (M := M+3) (pa.trans_le hy.1) hd (w.trans l)
      (abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩) |>.trans
        (by unfold E; ring_nf; exact le_rfl)
  have m₀ : a ∈ Icc a (a+b) := ⟨le_rfl,by linarith⟩
  have m₁ : a+b ∈ Icc a (a+b) := ⟨by linarith,le_rfl⟩
  have lo := (abs_le.mp (f a m₀ k le_rfl (by omega))).1
  have hi := (abs_le.mp (f (a+b) m₁ k le_rfl (by omega))).2
  have q₁ := abs_le.mp (f (a+b) m₁ (k+1) (by omega) (by omega))
  have q₂ := abs_le.mp (f (a+b) m₁ (k+2) (by omega) le_rfl)
  have v := excess_bounds k pa.le hb
  have z := mul_le_mul_of_nonneg_right u (show 0 ≤ E by unfold E; positivity)
  change |excess (a+b) k - excess a k - poissonTail (a+b) (k+1) -
      poissonTail (a+b) (k+2) + b * exp (-b) - thresholdFn b| ≤ (M+2)*E
  rw [thresholdFn,abs_le]
  constructor <;> linarith [mul_le_mul_of_nonneg_left lo hb.le,
    mul_le_mul_of_nonneg_left hi hb.le]

theorem D_uniform (M : ℝ) (hM : 0 < M) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ a : ℝ in atTop,
      ∀ b : ℝ, 0 < b → b ≤ M → |D a b - thresholdFn b| < ε := by
  intro ε hε
  obtain ⟨d,hd⟩ := exists_nat_gt ((M+2)*((M+4)*exp 1)/ε)
  have p : 0 < (d:ℝ) := (show 0 < (M+2)*((M+4)*exp 1)/ε by positivity).trans hd
  filter_upwards [eventually_ge_atTop ((d:ℝ)^2+2)] with a ha
  intro b hb u
  refine (D_uniform_bound p ha hb u).trans_lt ?_
  rw [← mul_div_assoc,← mul_div_assoc,div_lt_iff₀ p,mul_comm ε]
  exact (div_lt_iff₀ hε).mp hd

end FinitePoissonSplitting
