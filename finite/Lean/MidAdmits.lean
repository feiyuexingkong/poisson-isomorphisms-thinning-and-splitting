module

public import MidHigh

@[expose] public section

/-! # Deterministic partitions throughout the middle segment -/
open MeasureTheory Set Filter Function IIDCloud PoissonGroups Real
noncomputable section
namespace FinitePoissonSplitting
namespace Mid
open Trial

def errL (t x y : ℝ) : ℕ → ℝ
  | 1 => t*x
  | 3 => -t*x+expTerm t 3*y
  | n => -reserve t n*y

def errR (t x : ℝ) : ℕ → ℝ
  | 1 => -t*x
  | 3 => t*x
  | _ => 0

lemma errL_sum (t x y : ℝ) : HasSum (errL t x y) 0 := by
  have h : HasSum (errL t x y) (∑ i ∈ Finset.range 6, errL t x y i) := by
    refine hasSum_sum_of_ne_finset_zero ?_
    intro i hi
    rw [Finset.mem_range] at hi
    unfold errL
    split
    · omega
    · omega
    unfold reserve
    split <;> first | omega | ring
  convert h using 1
  norm_num [Finset.sum_range_succ,errL,reserve]
  ring

lemma errR_sum (t x : ℝ) : HasSum (errR t x) 0 := by
  have h : HasSum (errR t x) (∑ i ∈ Finset.range 4, errR t x i) := by
    refine hasSum_sum_of_ne_finset_zero ?_
    intro i hi
    rw [Finset.mem_range] at hi
    unfold errR
    split <;> first | omega | rfl
  convert h using 1
  norm_num [Finset.sum_range_succ,errR]

variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
  (ν : Measure S) [IsProbabilityMeasure ν] [NullSingletonClass ν] {t : ℝ}

theorem Segment.admits (h : Segment t) : Admits ν (a t) (b t) := by
  obtain ⟨F₁,M,h₁⟩ := one ν h
  obtain ⟨F₃,B,h₃⟩ := three M h
  have layers (n : ℕ) : ∃ F : Outputs S n, ∀ U, MeasurableSet U →
      leftErr ν t F U = errL t (M.bias U) (B.excessIntegral U) n ∧
      rightErr ν t F U = errR t (M.bias U) n := by
    by_cases hi : 4 ≤ n
    · obtain ⟨F,v⟩ := high h hi B
      refine ⟨F,fun U hu => ?_⟩
      unfold errL errR
      split
      · omega
      · omega
      exact v U hu
    push Not at hi
    interval_cases n
    · exact ⟨trivialLayer S 0,fun U _ => by
        simpa [errL,errR,reserve] using full_layer ν (n := 0) (Or.inl rfl) t U⟩
    · exact ⟨F₁,h₁⟩
    · exact ⟨trivialLayer S 2,fun U _ => by
        simpa [errL,errR,reserve] using full_layer ν (n := 2) (Or.inr rfl) t U⟩
    · exact ⟨F₃,h₃⟩
  choose F p using layers
  refine h.margins.admits F ?_ ?_
  · intro U hu
    rw [total]
    exact (errL_sum t (M.bias U) (B.excessIntegral U)).congr_fun fun n => (p n U hu).1
  · intro U hu
    rw [total]
    exact (errR_sum t (M.bias U)).congr_fun fun n => (p n U hu).2

end Mid

variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
  (ν : Measure S) [IsProbabilityMeasure ν] [NullSingletonClass ν] {t : ℝ}

theorem middle_interval (l : 3586/1000 ≤ t) (u : t ≤ 4159/1000) :
    Admits ν (87/125*t) (38/125*t) := Mid.Segment.admits ν ⟨l,u⟩

end FinitePoissonSplitting
