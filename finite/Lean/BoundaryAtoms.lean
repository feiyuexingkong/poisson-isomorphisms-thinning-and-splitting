module

public import GainBounds
public import FarCoupling

@[expose] public section

/-! # Finite bounds for atoms adjacent to the last whole input -/
open MeasureTheory Set Filter Function Real PoissonGroups
open scoped Topology
noncomputable section
namespace FinitePoissonSplitting
namespace Closing


variable {a b : ℝ} {K i : ℕ}

namespace Band
variable (h : Band a b K)
include h

lemma last_q (l : K ≤ i+10) (u : i ≤ K+1) :
    9999/10000 * mass a (i+1) ≤ mass a i ∧
    mass a i ≤ 10001/10000 * mass a (i+1) := by
  have x : (K:ℝ) ≤ i+10 := by exact_mod_cast l
  have y : (i:ℝ) ≤ K+1 := by exact_mod_cast u
  have r : 9999/10000*a ≤ (i:ℝ)+1 := by linarith [h.large,h.key.1]
  have w : (i:ℝ)+1 ≤ 10001/10000*a := by linarith [h.large,h.key.2,h.high]
  have p := mass_nonneg h.pa.le (i+1)
  constructor <;> apply (mul_le_mul_iff_right₀ h.pa).mp
  all_goals linarith [mass_succ a i,mul_le_mul_of_nonneg_right r p,mul_le_mul_of_nonneg_right w p]

lemma last_flow (l : K ≤ i+10) (u : i ≤ K+2) :
    1288/1000 * mass a i ≤ flow a b i ∧ flow a b i ≤ 1291/1000 * mass a i := by
  rw [← gain_eq h.pa]
  exact ⟨mul_le_mul_of_nonneg_right (h.gain_last l) (mass_nonneg h.pa.le _),
    mul_le_mul_of_nonneg_right (h.gain_upper u) (mass_nonneg h.pa.le _)⟩

lemma last_p (l : K ≤ i+10) (u : i ≤ K+1) :
    996/1000 * mass a i ≤ mass (a+b) (i+1) ∧
    mass (a+b) (i+1) ≤ 1004/1000 * mass a i := by
  obtain ⟨f,g⟩ := h.last_flow l (by omega)
  obtain ⟨z,w⟩ := h.last_flow (i := i+1) (by omega) (by omega)
  obtain ⟨p,q⟩ := h.last_q l u
  constructor <;> linarith [flow_step a b i,mass_nonneg h.pa.le i]

lemma boundary_size :
    28/100 * mass a K ≤ boundary a b K ∧ boundary a b K ≤ 3/10 * mass a K := by
  have e : boundary a b K = flow a b K - mass (a+b) (K+1) := by
    rw [boundary,flow,poissonTail_succ (a+b) (K+1)]
    ring
  obtain ⟨f,g⟩ := h.last_flow (i := K) (by omega) (by omega)
  obtain ⟨p,q⟩ := h.last_p (i := K) (by omega) (by omega)
  constructor <;> linarith [mass_nonneg h.pa.le K]

lemma first_required :
    1/2 * mass a K ≤ upperSingles a b K (K+1) := by
  rw [upperSingles,ite_eq_left (Nat.lt_succ_self _)]
  apply le_trans _ (le_max_left ..)
  obtain ⟨p,q⟩ := h.last_q (i := K) (by omega) (by omega)
  obtain ⟨z,w⟩ := h.last_q (i := K+1) (by omega) (by omega)
  have r := (h.last_flow (i := K+2) (by omega) le_rfl).2
  unfold delta
  unfold flow at r
  linarith [poissonTail_succ a (K+1),poissonTail_succ a (K+2),mass_nonneg h.pa.le K]

end Band

end Closing
end FinitePoissonSplitting
