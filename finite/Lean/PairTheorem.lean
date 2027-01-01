module

public import BinaryAverage
public import PairSharp

@[expose] public section

/-! # The exact two-size threshold and the total variation obstruction -/
open MeasureTheory Set Filter Function IIDCloud PoissonGroups EquivariantThinning.Cube
open UniversalPoisson.Codes
noncomputable section
namespace FinitePoissonSplitting
namespace Pairs
open Roles Trial



variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] (ν : Measure S)
    [IsProbabilityMeasure ν] [NullSingletonClass ν] {p : ℝ}

theorem exact_sufficient (h : Range p) (hp : p ≤ 2/3) : exactSplit ν p := by
  let s := 1-2*rho p
  have lo : 0 ≤ s := by
    have u : rho p ≤ 1/2 := (div_le_iff₀ h.pos).mpr (by linarith)
    unfold s
    linarith
  have hi : s ≤ 1 := sub_le_self _ (mul_nonneg (by norm_num) h.rho_nonneg)
  let D := binary (source ν) lo hi
  have e : (1-s)/2 = rho p := by unfold s; ring
  have q := D.option
  rw [e] at q
  refine q.toExact h ?_
  have v : 0 < 1+s := by linarith
  have a : p*(1+s) = 2*(1-p) := by unfold s; linarith [h.mass]
  unfold reward
  field_simp
  linarith

theorem pair_result (h : Range p) :
    (exactSplit ν p ↔ p ≤ 2/3) ∧
    (2/3 < p → ∀ F G, CountSplit ν p F G →
      (1-p)*rho p*(2*rho p-1) ≤ tv ((input ν p).map F) (targetA ν p)) ∧
    (∀ k : ℕ, 3 ≤ k → p = (k:ℝ)/(k+1) →
      ∃ F G, CountSplit ν p F G ∧ (input ν p).map G = targetB ν p ∧
        tv ((input ν p).map F) (targetA ν p) = (1-p)*rho p*(2*rho p-1)) :=
  ⟨⟨exact_necessary h,exact_sufficient ν h⟩,fun _ _ _ c => tv_lower h c,
    fun _ u e => sharp_ratio u e⟩

end Pairs
end FinitePoissonSplitting
