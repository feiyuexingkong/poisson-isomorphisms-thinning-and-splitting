module

public import GroupCode
public import CountTable

@[expose] public section

/-!
# Real codes for unordered inputs without a group action

An injective Borel code of the entire tuple has diffuse one-coordinate
sections and separates the labellings of every simple input.
-/
open MeasureTheory Set Filter Function IIDCloud EquivariantThinning.Cube
open Real PoissonGroups
noncomputable section
namespace FinitePoissonSplitting

variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
  (ν : Measure S) [IsProbabilityMeasure ν] [NullSingletonClass ν]

def plainCode (n : ℕ) : OrderCode ν ∅ n where
  value := embeddingReal (Fin n → S)
  meas := measurable_embeddingReal _
  stable := by intro g hg; exact False.elim hg
  diffuse := by
    intro i
    filter_upwards with x
    intro t
    by_cases ht : ∃ w : Fin n → S, embeddingReal _ w = t
    · obtain ⟨w,rfl⟩ := ht
      filter_upwards [avoid_value ν i (w i)] with y hy
      intro he
      have e := congrFun ((measurableEmbedding_embeddingReal _).injective he) i
      rw [fresh_eq] at e
      exact hy e
    exact ae_of_all _ fun y he => ht ⟨_,he⟩
  distinct := by
    filter_upwards [ae_injective ν n] with x hx
    intro ρ σ h
    have e := (measurableEmbedding_embeddingReal _).injective h
    exact Equiv.ext fun i => hx (congrFun e i)

theorem scale_of_large {a b : ℝ} (ha : 0 < a) (hle : b ≤ a) (h : 3*√a ≤ b) :
    Scale a b := by
  have p := sqrt_pos_of_pos ha
  have q := sq_sqrt ha.le
  have u : 3 ≤ √a := le_of_mul_le_mul_right (by nlinarith) p
  exact ⟨by nlinarith, by linarith, by nlinarith⟩

def largePlan {a b : ℝ} (ha : 0 < a) (hle : b ≤ a) (h : 3*√a ≤ b) :
    CountPlan a b 2 := translationPlan (scale_of_large ha hle h) hle

theorem scale_on_ray {a θ : ℝ} (hθ : 0 < θ) (ha : 9 / θ^2 ≤ a) : 3*√a ≤ θ*a := by
  have p : 0 < a := (by positivity : 0 < 9 / θ^2).trans_le ha
  have q := (div_le_iff₀ (sq_pos_of_pos hθ)).mp ha
  have r : 3 ≤ θ*√a := by
    have e : 9 ≤ (θ*√a)^2 := by rw [mul_pow, Real.sq_sqrt p.le, mul_comm]; exact q
    nlinarith [show 0 ≤ θ*√a by positivity]
  simpa only [mul_assoc, Real.mul_self_sqrt p.le] using
    mul_le_mul_of_nonneg_right r (Real.sqrt_nonneg a)

end FinitePoissonSplitting
