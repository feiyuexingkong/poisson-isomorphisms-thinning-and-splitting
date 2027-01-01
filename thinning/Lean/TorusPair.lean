module

public import PairAngles
public import PairIntervals
public import FullMatching

@[expose] public section

/-!
# Two-point criteria from coordinate data

The laws, actions, statistic and orbit graph are all derived from J and w.
-/
open MeasureTheory Set Filter
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Tori
namespace Coordinates
open TV Flow

variable {I D : Type*} [Fintype I] [Fintype D]
variable [MeasurableSpace I] [MeasurableSingletonClass I]
variable (J : I → Finset D) (nonempty : ∀ i, (J i).Nonempty)
variable (w : I → ℝ) (pos : ∀ i, 0 < w i) (total : ∑ i, w i = 1)

theorem pair_flow :
    let F := family J nonempty w pos total
    tau F.law F.G = 0 ∧
    (∀ t ∈ Icc (0:ℝ) 1,
      IsLeast {x : ℝ | ∃ f, PairOutput F.G f ∧ pairLoss F.law t f = x} (F.minimum t) ∧
      pairBest F.law F.G t = F.minimum t) ∧
    (∃ C : Set (Set ℝ), C.Finite ∧ (∀ B ∈ C, ∃ a b, B = Icc a b) ∧
      {t ∈ Icc (0:ℝ) 1 | pairBest F.law F.G t = 0} = ⋃₀ C) ∧
    IsLeast {p | ∃ h, F.Endpoint h ∧
      worst (fun B => F.weight B ^ 2 + 2 * F.cross h B - F.weight B) = p}
      (pairBest F.law F.G 1) := by
  intro F
  exact ⟨F.tau_zero,fun _ ht => F.pair_flow ht.1 ht.2,F.profile_intervals,F.full_formula⟩

theorem two_test :
    let F := family J nonempty w pos total
    (Universal F.law F.G → ∀ t ∈ Icc (0:ℝ) 1, pairBest F.law F.G t = 0) ∧
    (ExactPair F.law F.G 1 ↔ F.FullTest) ∧
    (F.FullTest ↔ pairBest F.law F.G 1 = 0) := by
  intro F
  exact ⟨fun a _ ht => universal_pair_test a ht.1 ht.2,F.full_test_iff,
    F.full_test_iff.symm.trans (F.exact_iff_zero zero_le_one le_rfl)⟩

end Coordinates
end Tori
end EquivariantThinning
