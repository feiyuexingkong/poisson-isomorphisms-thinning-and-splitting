module

public import TrialSum
public import TripleContest
public import LowerBudget

@[expose] public section

/-!
# Cancelling the pair bias over the whole process

Layer two supplies two whole-pair events. The contest on layer
three leaves only a multiple of the second discrepancy on each
side. The common tests on layers four and above cancel both.
-/
open MeasureTheory Set Filter Function Real IIDCloud PoissonGroups
noncomputable section
namespace FinitePoissonSplitting
namespace Lower
open Trial

variable {S : Type*} [MeasurableSpace S] {ν : Measure S}
  {a b : ℝ} {n : ℕ} {U : Set (Cloud S)}

abbrev Types (ν : Measure S) (a b : ℝ) := PairTypes ν (probA a b) (probB a b)

def errorA (a b : ℝ) (n : ℕ) (l r : ℝ) :=
  (if n = 2 then p a b*l else 0) +
  (if n = 3 then -(p a b*l) - priceA a b*r else 0) + rateA a b n*r

def errorB (a b : ℝ) (n : ℕ) (r : ℝ) :=
  (if n = 2 then p a b*r else 0) +
  (if n = 3 then -(p a b*r) + priceB a b*r else 0) - rateB a b n*r

def LeftLaw (D : Types ν a b) (T : Outputs S n) : Prop :=
  ∀ U, MeasurableSet U → outcome ν (expTerm (a+b) n) T.f U =
    target ν (slice (table a b) n) (initial n) U +
      errorA a b n (D.A.excessIntegral U) (D.B.excessIntegral U)

def RightLaw (D : Types ν a b) (T : Outputs S n) : Prop :=
  ∀ U, MeasurableSet U → outcome ν (expTerm (a+b) n) T.g U =
    target ν (slice (table a b) n) (terminal n) U +
      errorB a b n (D.B.excessIntegral U)

variable [IsProbabilityMeasure ν] [MeasurableEq S]

lemma bias_A (D : Types ν a b) (hu : MeasurableSet U) :
    D.bias (left a b) U =
      -(p a b*D.A.excessIntegral U) - priceA a b*D.B.excessIntegral U := by
  have e := D.excess_sum hu
  rw [Fin.sum_univ_three] at e
  change D.A.excessIntegral U + D.B.excessIntegral U + D.R.excessIntegral U = 0 at e
  rw [PairTypes.bias,Fin.sum_univ_three]
  change slack a b * D.A.excessIntegral U +
    (q a b-priceA a b) * D.B.excessIntegral U + q a b * D.R.excessIntegral U = _
  unfold slack
  linarith [congrArg (q a b * ·) e]

lemma bias_B (D : Types ν a b) (hu : MeasurableSet U) :
    D.bias (right a b) U =
      -(p a b*D.B.excessIntegral U) + priceB a b*D.B.excessIntegral U := by
  have e := D.excess_sum hu
  rw [Fin.sum_univ_three] at e
  change D.A.excessIntegral U + D.B.excessIntegral U + D.R.excessIntegral U = 0 at e
  rw [PairTypes.bias,Fin.sum_univ_three]
  change remB a b * D.A.excessIntegral U +
    (slack b a-plainB a b) * D.B.excessIntegral U + remB a b * D.R.excessIntegral U = _
  rw [slack,p_swap,remB]
  linarith [congrArg ((q b a - priceB a b - plainB a b) * ·) e]

omit [IsProbabilityMeasure ν] [MeasurableEq S] in
lemma target_three (ν : Measure S) (a b : ℝ) (L : Side 3) (U : Set (Cloud S)) :
    target ν (slice (table a b) 3) L U =
      m12 a b * base ν U (L.size 1) + m21 a b * base ν U (L.size 2) := by
  change (∑ k : Fin 4, slice (table a b) 3 k * base ν U (L.size k)) = _
  rw [Fin.sum_univ_succ,Fin.sum_univ_three]
  change table a b 0 3 * base ν U (L.size 0) +
    (table a b 1 2 * base ν U (L.size 1) + table a b 2 1 * base ν U (L.size 2) +
    table a b 3 0 * base ν U (L.size 3)) = _
  rw [(axes a b (le_refl 3)).1,(axes a b (le_refl 3)).2,
    small a b (by decide) (by decide),small a b (by decide) (by decide),
    zero_mul,zero_mul,zero_add,add_zero]
  rfl

namespace Range
variable (h : Range a b)
include h

omit [MeasurableEq S] [IsProbabilityMeasure ν] in
lemma errorA_sum (l r : ℝ) : HasSum (fun n => errorA a b n l r) 0 := by
  have e := ((Upper.single_sum 2 (p a b*l)).add
    (Upper.single_sum 3 (-(p a b*l) - priceA a b*r))).add (h.rateA_sum.mul_right r)
  simpa only [show p a b*l+(-(p a b*l)-priceA a b*r)+priceA a b*r = 0 by ring] using! e

omit [MeasurableEq S] [IsProbabilityMeasure ν] in
lemma errorB_sum (r : ℝ) : HasSum (fun n => errorB a b n r) 0 := by
  have e := ((Upper.single_sum 2 (p a b*r)).add
    (Upper.single_sum 3 (-(p a b*r) + priceB a b*r))).sub (h.rateB_sum.mul_right r)
  simpa only [show p a b*r+(-(p a b*r)+priceB a b*r)-priceB a b*r = 0 by ring] using! e

omit h in
lemma tiny (hn : n ≤ 1) (D : Types ν a b) :
    LeftLaw D (trivialLayer S n) ∧ RightLaw D (trivialLayer S n) := by
  have z : table a b 0 1 = 0 := small a b (by decide) (by decide)
  have e (U : Set (Cloud S)) := tiny_outputs (ν := ν) hn _ (diagonal a b n) (fun _ => z) U
  constructor
  · intro U _
    simpa [errorA,rateA,rate,usePair,show n ≠ 2 by omega,show n ≠ 3 by omega,
      show n ≠ 5 by omega,show n ≠ 6 by omega,show ¬ 7 ≤ n by omega] using (e U).1
  · intro U _
    simpa [errorB,rateB,rate,usePair,show n ≠ 2 by omega,show n ≠ 3 by omega,
      show n ≠ 5 by omega,show n ≠ 6 by omega,show ¬ 7 ≤ n by omega] using (e U).2

variable [NullSingletonClass ν]

omit [MeasurableEq S] in
lemma pair [StandardBorelSpace S] (ν : Measure S) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] :
    ∃ (T : Outputs S 2) (D : Types ν a b), LeftLaw D T ∧ RightLaw D T := by
  have l : slots a b 2 (initial 2).all / expTerm (a+b) 2 = probA a b := by
    rw [left_slot,small a b (by decide) (by decide),p_eq]
    rfl
  have r : slots a b 2 (terminal 2).all / expTerm (a+b) 2 = probB a b := by
    rw [right_slot,small a b (by decide) (by decide),p_eq]
    rfl
  obtain ⟨T,D,f,g⟩ := both_endpoints ν (h.mass 2) l r h.bound
  refine ⟨T,D,fun U hu => ?_,fun U hu => ?_⟩
  · simpa [errorA,rateA,rate,usePair,p_eq] using! f U hu
  · simpa [errorB,rateB,rate,usePair,p_eq] using! g U hu

omit [MeasurableEq S] in
lemma triple [StandardBorelSpace S] (D : Types ν a b) :
    ∃ T : Outputs S 3, LeftLaw D T ∧ RightLaw D T := by
  obtain ⟨T,f,g⟩ := contest_layer h.contest D
  refine ⟨T,fun U hu => ?_,fun U hu => ?_⟩
  · rw [N_eq,f U hu,target_three,h.left_avg,h.right_avg,bias_A D hu]
    norm_num [errorA,rateA,rate,usePair]
    rfl
  · rw [N_eq,g U hu,target_three,h.left_avg,h.right_avg,bias_B D hu,
      add_comm (m21 a b * _)]
    norm_num [errorB,rateB,rate,usePair]
    rfl

omit [MeasurableEq S] in
lemma high [StandardBorelSpace S] (D : Types ν a b) (hn : 4 ≤ n) :
    ∃ T : Outputs S n, LeftLaw D T ∧ RightLaw D T := by
  obtain ⟨T,f,g⟩ := (h.shared hn).apply_pair D.B
  refine ⟨T,fun U hu => ?_,fun U hu => ?_⟩
  · simpa [errorA,show n ≠ 2 by omega,show n ≠ 3 by omega] using! f U hu
  · simpa [errorB,show n ≠ 2 by omega,show n ≠ 3 by omega,sub_eq_add_neg] using! g U hu

omit [MeasurableEq S] in
theorem layers [StandardBorelSpace S] (ν : Measure S) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] :
    ∃ (D : Types ν a b) (T : ∀ n, Outputs S n), ∀ n, LeftLaw D (T n) ∧ RightLaw D (T n) := by
  obtain ⟨T₂,D,r⟩ := h.pair ν
  have all (n : ℕ) : ∃ T : Outputs S n, LeftLaw D T ∧ RightLaw D T := by
    by_cases hi : 4 ≤ n
    · exact h.high D hi
    by_cases e : n = 3
    · subst n
      exact h.triple D
    by_cases e : n = 2
    · subst n
      exact ⟨T₂,r⟩
    exact ⟨_,tiny (by omega : n ≤ 1) D⟩
  choose T t using all
  exact ⟨D,T,t⟩

omit [MeasurableEq S] in
theorem admits [StandardBorelSpace S] (ν : Measure S) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] : Admits ν a b := by
  have m : Margins a b (table a b) := ⟨h.apos,h.bpos,h.nonneg,h.row,h.col⟩
  obtain ⟨D,T,r⟩ := h.layers ν
  refine m.admits T (fun U hu => ?_) (fun U hu => ?_)
  · refine (h.errorA_sum (D.A.excessIntegral U) (D.B.excessIntegral U)).congr_fun fun n => ?_
    rw [(r n).1 U hu,add_sub_cancel_left]
  · refine (h.errorB_sum (D.B.excessIntegral U)).congr_fun fun n => ?_
    rw [(r n).2 U hu,add_sub_cancel_left]

end Range
end Lower
end FinitePoissonSplitting
