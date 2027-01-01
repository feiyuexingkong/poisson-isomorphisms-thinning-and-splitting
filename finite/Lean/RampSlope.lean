module

public import Ramp

@[expose] public section

/-! # Uniform slope bounds for the two parts of the ramp -/
open MeasureTheory Set Filter Function Real PoissonGroups
open scoped Topology
noncomputable section
namespace FinitePoissonSplitting
namespace Completion


variable {a ε u : ℝ}

lemma negative_step (he : 0 < ε) (ha : (1+10/ε)*(1+2/ε) ≤ a) (i : ℕ) :
    a/((i:ℝ)+1)*negative a ε (i+1) - negative a ε i ≤ 6*ε/10 := by
  by_cases hi : ((i+1:ℕ):ℝ)+1+10/ε ≤ a
  · rw [negative,level_full he hi]
    linarith [negative_ge a ε i]
  have h : a/((i:ℝ)+1) ≤ 1+ε/2 := by
    push_cast at hi
    have p : (1+10/ε)*(2/ε) ≤ (i:ℝ)+1 := by linarith
    rw [← mul_div_assoc,div_le_iff₀ he] at p
    rw [div_le_iff₀ (by positivity)]
    linarith
  have e : negative a ε (i+1) - negative a ε i ≤ ε/10 := by
    unfold negative
    linarith [level_change he a i]
  linarith [mul_le_mul_of_nonneg_right h (negative_ge a ε (i+1)),
    mul_le_of_le_one_right he.le (negative_le a ε (i+1))]

lemma ramp_profile (he : 0 < ε) (hu : ε ≤ 1/100)
    (ha : (1+10/ε)*(1+2/ε) ≤ a) (hp : 0 ≤ u) (hw : u ≤ 1+ε)
    (hs : HasSum (fun i => mass a i * ramp a ε u i) 0) :
    Profile a ε (ramp a ε u) := by
  have pa : 0 < a := (show 0 < (1+10/ε)*(1+2/ε) by positivity).trans_le ha
  refine ⟨hs,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    have k : (i:ℝ) ≤ 4 := by exact_mod_cast hi
    have l : 4 ≤ 2/ε := (le_div_iff₀ he).mpr (by linarith)
    have e : (i:ℝ)+1+10/ε ≤ a := by nlinarith [show 0 < 10/ε by positivity]
    simp [ramp,negative,positive,level_full he e,up,
      max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr k) pa.le)]
  · intro i
    rw [ramp]
    linarith [negative_le a ε i,mul_nonneg hp (positive_ge a ε i)]
  · intro i
    rw [ramp]
    linarith [negative_ge a ε i,mul_le_of_le_one_right hp (positive_le pa he i)]
  · intro i
    rw [ramp,mul_div_assoc]
    exact (sub_le_self _ (negative_ge a ε i)).trans
      (mul_le_mul hw (positive_bound pa ε i) (positive_ge _ _ _) (by positivity))
  · intro i hi
    simp [ramp,negative,positive,level_end he hi]
  · intro i
    unfold ramp
    linarith [mul_le_mul_of_nonneg_left (positive_step pa he i) hp,
      mul_le_mul_of_nonneg_right hw he.le, negative_step he ha i,
      mul_le_mul_of_nonneg_right hu he.le]

end Completion
end FinitePoissonSplitting
