module

public import FiniteHead

@[expose] public section

/-!
# Positive tails with arbitrary asymptotic gap ratio

When the desired ratio is zero, the ratio at step n is 1/(n+1).
Otherwise it is constant. In both cases the remaining mass drops by
at least a factor two at each step.
-/
open Set Filter
open scoped Topology
noncomputable section
namespace EquivariantThinning
namespace Label

structure Tail (ε η : ℝ) where
  w : ℕ → ℝ
  R : ℕ → ℝ
  start : R 0 = ε
  pos : ∀ i, 0 < w i
  rem : ∀ i, 0 < R i
  split : ∀ i, R i = w i + R (i+1)
  shrink : ∀ i, R (i+1) ≤ w i
  ratio : Tendsto (fun i => R (i+1) / w i) atTop (𝓝 η)

variable {ε η : ℝ}

theorem tail_exists (he : 0 < ε) (h : 0 ≤ η) (u : η ≤ 1) :
    Nonempty (Tail ε η) := by
  let c : ℕ → ℝ := fun n => if η = 0 then 1 / ((n:ℝ)+1) else η
  have cp (n) : 0 < c n := by
    unfold c
    split
    · positivity
    · exact h.lt_of_ne (Ne.symm ‹η ≠ 0›)
  have cu (n) : c n ≤ 1 := by
    unfold c
    split
    · exact (div_le_one (by positivity)).mpr (by simp)
    · exact u
  have cl : Tendsto c atTop (𝓝 η) := by
    by_cases z : η = 0
    · subst η
      simpa [c] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    · simp [c,z]
  let R : ℕ → ℝ := Nat.rec ε fun n r => c n * (r / (1+c n))
  let w := fun n => R n / (1+c n)
  have recR (n) : R (n+1) = c n * w n := rfl
  have rp (n) : 0 < R n := by
    induction n with
    | zero => exact he
    | succ n ih => exact mul_pos (cp n) (div_pos ih (add_pos zero_lt_one (cp n)))
  have wp (n) : 0 < w n := div_pos (rp n) (add_pos zero_lt_one (cp n))
  refine ⟨⟨w,R,rfl,wp,rp,?_,?_,?_⟩⟩
  · intro n
    rw [recR,← one_add_mul]
    exact (mul_div_cancel₀ _ (add_pos zero_lt_one (cp n)).ne').symm
  · intro n
    rw [recR]
    exact mul_le_of_le_one_left (wp n).le (cu n)
  · exact cl.congr' (Eventually.of_forall fun n => by
      change c n = R (n+1) / w n
      rw [recR,mul_div_cancel_right₀ _ (wp n).ne'])

namespace Tail
variable (t : Tail ε η)

lemma decay (n : ℕ) : t.R n ≤ ε * (1/2)^n := by
  induction n with
  | zero => simp [t.start]
  | succ n ih =>
    rw [pow_succ]
    linarith only [ih,t.shrink n,t.split n]

lemma to_zero : Tendsto t.R atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).const_mul ε
  rw [mul_zero] at h
  exact squeeze_zero (fun n => (t.rem n).le) t.decay h

lemma partial_sum (n : ℕ) : ∑ i ∈ Finset.range n, t.w i = ε - t.R n := by
  have e : t.w = fun i => t.R i - t.R (i+1) := funext fun i => by linarith only [t.split i]
  rw [e,Finset.sum_range_sub',t.start]

lemma total : HasSum t.w ε := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun i => (t.pos i).le)]
  simp only [t.partial_sum]
  simpa only [sub_zero] using t.to_zero.const_sub ε

lemma w_zero : Tendsto t.w atTop (𝓝 0) := t.total.summable.tendsto_atTop_zero

lemma w_le (n) : t.w n ≤ t.R n := by linarith only [t.split n,t.rem (n+1)]

lemma antitone : Antitone t.w :=
  antitone_nat_of_succ_le (fun n => (t.w_le _).trans (t.shrink n))

lemma w_bound (n) : t.w n ≤ ε := le_hasSum t.total n (fun i _ => (t.pos i).le)

lemma squares : Summable (fun n => t.w n ^ 2) := by
  refine Summable.of_nonneg_of_le (fun n => sq_nonneg _) (fun n => ?_)
    (t.total.summable.mul_left ε)
  rw [sq]
  exact mul_le_mul_of_nonneg_right (t.w_bound _) (t.pos _).le

lemma energy_bounds : 0 ≤ energy t.w ∧ energy t.w ≤ ε^2 := by
  refine ⟨tsum_nonneg fun _ => sq_nonneg _,?_⟩
  rw [sq]
  refine hasSum_le (fun n => ?_) t.squares.hasSum (t.total.mul_left ε)
  rw [sq]
  exact mul_le_mul_of_nonneg_right (t.w_bound _) (t.pos _).le

end Tail
end Label
end EquivariantThinning
