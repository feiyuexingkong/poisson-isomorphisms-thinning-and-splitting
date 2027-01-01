module

public import RampMass

@[expose] public section

/-! # Normalizing the signed ramp for a fixed positive gap -/
open MeasureTheory Set Filter Function Real PoissonGroups
open scoped Topology
noncomputable section
namespace FinitePoissonSplitting
namespace Completion


variable {a b t ε : ℝ}

theorem profile_exists (he : 0 < ε) (hu : ε ≤ 1/100) :
    ∀ᶠ a : ℝ in atTop, ∃ s, Profile a ε s := by
  let M := 2+10/ε
  have p : 0 < M := by unfold M; positivity
  obtain ⟨d,hd⟩ := exists_nat_gt ((M+1) * exp 1 / (ε/10))
  have pd : 0 < (d:ℝ) := (show 0 < (M+1) * exp 1 / (ε/10) by positivity).trans hd
  filter_upwards [eventually_ge_atTop ((1+10/ε)*(1+2/ε)),
      eventually_ge_atTop (40/ε),eventually_ge_atTop ((d:ℝ)^2+1+M)] with a ha r l
  let k := ⌊a-(1+10/ε)⌋₊
  have e : (k:ℝ)+1+10/ε ≤ a := by
    unfold M at l
    have t : 0 ≤ a-(1+10/ε) := by linarith [sq_nonneg (d:ℝ)]
    unfold k
    linarith [Nat.floor_le t]
  have f : a-M < (k:ℝ) := by
    unfold M k
    linarith [Nat.lt_floor_add_one (a-(1+10/ε))]
  have pa : 0 < a := by linarith [sq_nonneg (d:ℝ)]
  apply close_profile he hu ha _ e
  · have m := tail_half_near pa pd (k := k) (M := M) (by linarith)
      (abs_le.mpr ⟨by unfold M; linarith [show 0 < 10/ε by positivity],by linarith⟩)
    rw [← mul_div_assoc] at m
    have y : (M+1)*exp 1/d < ε/10 := by
      rw [div_lt_iff₀ pd,mul_comm (ε/10)]
      exact (div_lt_iff₀ (by positivity)).mp hd
    linarith [(abs_le.mp m).2]
  · rw [div_le_iff₀ pa]
    linarith [(div_le_iff₀ he).mp r]

end Completion
end FinitePoissonSplitting
