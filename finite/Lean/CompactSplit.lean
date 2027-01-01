module

public import LayerSequence
public import Regroup

@[expose] public section

/-!
# Deterministic splitting inside a finite block

A count plan and an invariant code on each large stratum suffice. The
result includes the partition for every finite configuration, both
unconditional Poisson marginals, and the strict conditional bound on
the first stratum above the cutoff.
-/

open MeasureTheory Set Filter Function IIDCloud EquivariantThinning.Cube
open FinitePoissonSplitting
noncomputable section
namespace PoissonGroups

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} {G : Set (S ≃ᵐ S)}
  {a b : ℝ} {m : ℕ}

/-- An unordered equivariant splitting, including the small-input
convention and its first conditional departure from that convention. -/
structure BlockSplit (ν : Measure S) (G : Set (S ≃ᵐ S)) (a b : ℝ) (m : ℕ)
    (F H : Cloud S → Cloud S) : Prop where
  left : Thinning G F
  right : Thinning G H
  part : ∀ c, Allocated c (F c) (H c)
  lawA : (process ν (a+b)).map F = process ν a
  lawB : (process ν (a+b)).map H = process ν b
  small : ∀ c : Cloud S, c.card ≤ m → F c = c
  strict : ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ Entire ν 1 q (F ∘ sample (n := m+1))

variable [StandardBorelSpace S] [IsProbabilityMeasure ν] [NullSingletonClass ν]

theorem budget_split (ν : Measure S) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (hG : ∀ g ∈ G, MeasurePreserving g ν ν) (codes : ∀ n, m < n → Nonempty (OrderCode ν G n))
    (hm : 1 ≤ m) (ha : 0 < a) (hb : 0 < b) (T : BudgetPlan a b m) :
    ∃ F H, BlockSplit ν G a b m F H := by
  obtain ⟨X,coh⟩ := coherent_layers hG codes hm ha hb T
  let F := assemble (fun n => (X n).f)
  let H := assemble (fun n => (X n).g)
  have hf : Thinning G F := assemble_thinning (fun n => (X n).fr)
  have hh : Thinning G H := assemble_thinning (fun n => (X n).gr)
  have ef (n : ℕ) : F ∘ sample (n := n) = (X n).f :=
    funext (assemble_sample (fun i => (X i).fr))
  have eh (n : ℕ) : H ∘ sample (n := n) = (X n).g :=
    funext (assemble_sample (fun i => (X i).gr))
  refine ⟨F,H,hf,hh,?_,?_,?_,?_,?_⟩
  · intro c
    have part := (X c.card).part (enum (⟨c,rfl⟩ : Class S c.card))
    rw [enum_sample] at part
    exact part
  · refine map_process ha hb (T.left ha hb) (fun i => (X i).A) F hf.meas ?_
    intro n
    rw [ef]
    exact (coh n).left
  · rw [add_comm a b]
    have mb := T.right ha hb
    rw [add_comm a b] at mb
    refine map_process hb ha mb (fun i => (X i).B) H hh.meas ?_
    intro n
    rw [eh]
    have e := (coh n).right
    rwa [add_comm a b] at e
  · intro c hc
    exact ((coh c.card).keep hc (enum (⟨c,rfl⟩ : Class S c.card))).trans (enum_sample _)
  · have hp := expTerm_pos (add_pos ha hb) (m+1)
    refine ⟨T.t (m+1) 0 / expTerm (a+b) (m+1),div_nonneg (T.nonneg _ _) hp.le,
      (div_lt_one hp).mpr T.strict,?_⟩
    rw [ef]
    intro w hw
    have e := (coh (m+1)).whole (Nat.lt_succ_self _) w hw
    rw [one_mul,div_mul_eq_mul_div,eq_div_iff hp.ne',mul_comm]
    exact e

theorem compact_split (ν : Measure S) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (hG : ∀ g ∈ G, MeasurePreserving g ν ν) (codes : ∀ n, m < n → Nonempty (OrderCode ν G n))
    (hm : 2 ≤ m) (ha : 0 < a) (hb : 0 < b) (T : CountPlan a b m) :
    ∃ F H, BlockSplit ν G a b m F H :=
  budget_split ν hG codes (by omega) ha hb T.budget

/-- The block size required in Theorem 1.1 of the manuscript. -/
theorem translation_block [Group S] [MeasurableMul₂ S] [MeasurableInv S]
    [ν.IsMulLeftInvariant] (h : Scale a b) (hle : b ≤ a) :
    ∃ F H, BlockSplit ν (lefts S) a b 2 F H := by
  refine compact_split ν ?_ (fun _ hn => ⟨groupCode ν hn⟩)
    (le_refl 2) h.cpos h.dpos (translationPlan h hle)
  rintro _ ⟨g,rfl⟩
  exact measurePreserving_mul_left ν g

end PoissonGroups
