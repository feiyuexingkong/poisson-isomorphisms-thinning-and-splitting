module

public import LowBand
public import Profile

@[expose] public section

/-!
# A necessary two-point test for universal Poisson thinning

No invariant pair statistic is needed. If the error at some positive
proportion were nonzero, using that error to choose a small intensity
would contradict the uniform profile bound.
-/
open MeasureTheory Set IIDCloud
noncomputable section
namespace EquivariantThinning
namespace TV
open Counts

variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
variable {ν : Measure S} [IsProbabilityMeasure ν] [NullSingletonClass ν]
variable {p q : Counts.Seq} {G : Set (S ≃ᵐ S)} {t a : ℝ}

omit [StandardBorelSpace S] [IsProbabilityMeasure ν] [NullSingletonClass ν] in
lemma feasible_price (h : Feasible ν G p q) : best ν G p q = 0 := by
  obtain ⟨T,ht,e⟩ := h
  have a := best_le (η := ν) (p := p) (q := q) ht
  rw [loss,e,dist_self] at a
  exact le_antisymm a (le_best fun _ _ => dist_nonneg)

omit [NullSingletonClass ν] in
lemma profile_zero (ν : Measure S) [IsProbabilityMeasure ν] (G : Set (S ≃ᵐ S)) :
    pairBest ν G 0 = 0 := by
  have h : PairOutput G (fun _ => ∅) := ⟨Row.erase,fun _ => by simp⟩
  refine le_antisymm ((pairBest_le h).trans (pairLoss_le h le_rfl zero_le_one ?_))
    pairBest_nonneg
  intro B _ no
  simp [mass,no,Measure.real]

theorem universal_pair_test (h : Universal ν G) (lo : 0 ≤ t) (hi : t ≤ 1) :
    pairBest ν G t = 0 := by
  rcases eq_or_lt_of_le lo with z|lt
  · subst t
    exact profile_zero _ _
  refine le_antisymm ?_ pairBest_nonneg
  by_contra! pos
  let a := pairBest ν G t / 18
  have ha : 0 < a := by unfold a; positivity
  have ha' : a ≤ 1 := by
    unfold a
    linarith [pairBest_le_one ν G lo hi]
  have hb := mul_pos lt (U_pos ha)
  have le := mul_le_of_le_one_left (U_nonneg ha.le) hi
  have ba := le.trans_lt (U_lt_self ha)
  have f := h a (t * U a) hb ba ((low_band ν ha ha' hb.le ba).mpr le)
  have r := profile_uniform ν G ha ha' lo hi
  rw [feasible_price f,zero_div,zero_sub,abs_neg,abs_of_pos pos] at r
  unfold a at r
  linarith

/-- The all-count-law implication does not depend on the geometric model. -/
theorem universal_of_all_counts
    (h : ∀ p q : Counts.Seq, Law p → Law q → Criterion p q 0 → Feasible ν G p q) :
    Universal ν G := by
  intro a b hb lt f
  have hp := pois_law (hb.trans lt).le
  have hq := pois_law hb.le
  exact h _ _ hp hq ((unrestricted_iff hp hq).mp f)

end TV
end EquivariantThinning
