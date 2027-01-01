module

public import CompactTheorem

@[expose] public section

/-!
# Encoding additional correlations in a pair of cells

For every large kept count i the two columns J and J+1 have positive
mass and no endpoint correction on the kept side. Opposite coefficients
weighted by the two masses preserve the unconditional row law.
-/

open MeasureTheory Set Filter Function IIDCloud EquivariantThinning.Cube
open FinitePoissonSplitting

noncomputable section
namespace PoissonGroups

variable {a b : ℝ} {m n : ℕ} {S : Type*} [MeasurableSpace S]
  {ν : Measure S} {G : Set (S ≃ᵐ S)}

namespace Correction

def scale (V : Correction ν G n) (c : ℝ) (hc : ‖c‖ ≤ 1) : Correction ν G n where
  v x := c * V.v x
  meas := measurable_const.mul V.meas
  stable g hg x := congrArg (c * ·) (V.stable g hg x)
  bound x := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (V.bound x)).trans hc
  osc x y := by
    rw [← mul_sub]
    have h : |V.v x - V.v y| ≤ 1/2 :=
      abs_le.mpr ⟨by linarith [V.osc y x],V.osc x y⟩
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (show |c| ≤ 1 from hc) (abs_nonneg _)).trans
      (by rw [one_mul]; exact h)
  tiny h x := by rw [V.tiny h x,mul_zero]
  law f hf := by
    simp only [mul_assoc,integral_const_mul,V.law f hf,mul_zero]

lemma bias_scale (V : Correction ν G n) (c : ℝ) (hc : ‖c‖ ≤ 1) (U : Set (Cloud S)) :
    bias (V.scale c hc) U = c * bias V U := by
  simp only [bias,scale,mul_assoc,integral_const_mul]

end Correction

structure Signal (a b : ℝ) (m : ℕ) where
  h : Adequate a b m
  J : ℕ
  col : b < J

namespace Signal

variable (R : Signal a b m)

def amp (i j : ℕ) : ℝ :=
  if a < i then
    (if j = R.J then R.h.plan.t i (R.J+1) / (R.h.plan.t i R.J + R.h.plan.t i (R.J+1)) else 0)
    - (if j = R.J+1 then R.h.plan.t i R.J / (R.h.plan.t i R.J + R.h.plan.t i (R.J+1)) else 0)
  else 0

lemma pos (i : ℕ) (hi : a < i) (j : ℕ) (hj : R.J ≤ j) :
    0 < R.h.plan.t i j := by
  have e := R.col.trans_le (show (R.J:ℝ) ≤ j by exact_mod_cast hj)
  rw [R.h.plan_far hi e]
  exact mul_pos (expTerm_pos R.h.cpos _) (expTerm_pos R.h.dpos _)

lemma start (i : ℕ) (hi : a < i) : 0 < R.amp i R.J := by
  have q := R.pos i hi _ (le_refl _)
  have p := R.pos i hi _ (Nat.le_succ _)
  rw [amp,ite_eq_left hi,ite_eq_left rfl,ite_eq_right (Nat.ne_of_lt (Nat.lt_succ_self _)),sub_zero]
  exact div_pos p (add_pos q p)

lemma zero (i : ℕ) : R.amp i 0 = 0 := by
  have hp := R.h.dpos.trans R.col
  have hj : 0 < R.J := by exact_mod_cast hp
  simp [amp,hj.ne]

lemma bound (i j : ℕ) : ‖R.amp i j‖ ≤ 1 := by
  by_cases hi : a < i
  · have q := R.pos i hi _ (le_refl _)
    have p := R.pos i hi _ (Nat.le_succ _)
    have z := add_pos q p
    have l := (div_le_one z).mpr (le_add_of_nonneg_left q.le)
    have u := (div_le_one z).mpr (le_add_of_nonneg_right p.le)
    have nl := div_nonneg p.le z.le
    have nu := div_nonneg q.le z.le
    rw [amp,ite_eq_left hi,Real.norm_eq_abs,abs_le]
    split_ifs <;> constructor <;> linarith
  simp [amp,hi]

lemma cancel (i : ℕ) : HasSum (fun j => R.h.plan.t i j * R.amp i j) 0 := by
  let f := fun j => R.h.plan.t i j * R.amp i j
  have p : HasSum f (∑ j ∈ ({R.J,R.J+1} : Finset ℕ), f j) :=
    hasSum_sum_of_ne_finset_zero (by
      intro j hj
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hj
      simp [f,amp,hj.1,hj.2])
  have e : (∑ j ∈ ({R.J,R.J+1} : Finset ℕ), f j) = 0 := by
    rw [Finset.sum_pair (Nat.ne_of_lt (Nat.lt_succ_self _))]
    by_cases hi : a < i
    · simp [f,amp,hi]
      ring
    · simp [f,amp,hi]
  rwa [e] at p

variable (C V : History ν G)

def tune (n : ℕ) : History ν G := fun i =>
  if i < n ∧ a < i then (C i).scale (R.amp i (n-i)) (R.bound _ _) else V i

lemma tune_self (n : ℕ) : R.tune C V n n = V n := by simp [tune]

lemma tune_eq {V W : History ν G} {i n : ℕ} (e : V i = W i) :
    R.tune C V n i = R.tune C W n i := by simp only [tune,e]

end Signal
end PoissonGroups
