module

public import ClusterRank

@[expose] public section

/-! # A small scale with superincreasing squared lengths -/
open Set Function Metric
noncomputable section
namespace UniversalPoisson.Clusters

variable {d : ℕ}

def radius (i : Vertex d) : ℝ :=
  if i.val = 0 then 0 else 4^i.val / (16 * 4^arms d)

theorem radius_zero : radius (0 : Vertex d) = 0 := by simp [radius]

theorem radius_small (i : Vertex d) : radius i < 1/8 := by
  unfold radius
  split
  · norm_num
  · rw [div_lt_iff₀ (by positivity)]
    have e : i.val ≤ arms d := Nat.le_of_lt_succ i.isLt
    linarith [pow_le_pow_right₀ (show (1:ℝ) ≤ 4 by norm_num) e,
      show 0 < (4:ℝ)^arms d by positivity]

theorem radius_nn (i : Vertex d) : 0 ≤ radius i := by
  unfold radius
  split <;> positivity

theorem radius_pos {i : Vertex d} (hi : 0 < i) : 0 < radius i := by
  unfold radius
  rw [ite_eq_right (show i.val ≠ 0 from (show 0 < i.val from hi).ne')]
  positivity

theorem radius_growth {i j : Vertex d} (h : i < j) : 2 * radius i ^ 2 < radius j ^ 2 := by
  have a : 4 * radius i ≤ radius j := by
    unfold radius
    rw [ite_eq_right (show j.val ≠ 0 from (show 0 < j.val from lt_of_le_of_lt (Fin.zero_le i) h).ne')]
    split
    · rw [mul_zero]
      positivity
    rw [← mul_div_assoc,mul_comm (4:ℝ),← pow_succ]
    exact div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (show i.val + 1 ≤ j.val from h)) (by positivity)
  have b := radius_nn i
  have c := radius_pos (lt_of_le_of_lt (Fin.zero_le _) h)
  nlinarith [mul_nonneg (sub_nonneg.mpr a) (show 0 ≤ radius j + 4 * radius i by positivity),
    sq_pos_of_pos c]

theorem super_rank {p : Tuple d}
    (h : ∀ i j, i < j → dist (p i) (p j) ^ 2 = radius i ^ 2 + radius j ^ 2) :
    Ranked p := by
  intro i j k l ij kl e
  have m : dist (p i) (p j)^2 < dist (p k) (p l)^2 := by
    rw [h i j ij,h k l kl]
    rcases e with a|⟨rfl,a⟩
    · linarith [radius_growth ij,radius_growth a,sq_nonneg (radius i),sq_nonneg (radius k)]
    · linarith [radius_growth a,sq_nonneg (radius i)]
  exact lt_of_pow_lt_pow_left₀ 2 dist_nonneg m

end UniversalPoisson.Clusters
