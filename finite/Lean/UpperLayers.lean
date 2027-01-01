module

public import UpperPlan
public import TrialLow

@[expose] public section

/-! # The layers of the analytic construction on [log 8, 3] -/
open MeasureTheory Set Filter Function Real IIDCloud PoissonGroups EquivariantThinning.Cube
noncomputable section
namespace FinitePoissonSplitting
namespace Upper
open Trial

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} {n : ℕ} {c : ℝ}

def slots (c : ℝ) (n : ℕ) (k : Slot n) := table c k.val (n-k.val)

lemma left_slot (c : ℝ) (n : ℕ) : slots c n (initial n).all = table c n 0 := by
  have h : (initial n).all.val = n := (initial n).all_size
  rw [slots,h,Nat.sub_self]

lemma right_slot (c : ℝ) (n : ℕ) : slots c n (terminal n).all = table c 0 n := by
  have h : (terminal n).all.val = 0 := (initial_terminal n).swap.all_zero
  rw [slots,h,Nat.sub_zero]

lemma Range.mass (h : Range c) (n : ℕ) : ConstantMass (P c n) (slots c n) where
  pos := h.p_pos _
  nonneg _ := h.nonneg _ _
  total := ((initial_terminal n).fold (table c)).trans (h.diagonal n)

abbrev PairMask (ν : Measure S) (c : ℝ) := Mask ν 2 (u c / P c 2)
abbrev TripleMask (ν : Measure S) (c : ℝ) := Mask ν 3 (v c / P c 3)

def pairAttempt (h : Range c) (hn : 4 ≤ n) (A : PairMask ν c) :
    Attempt ν (initial n) (terminal n) :=
  ⟨2,_,pair S hn,A,testA c n,h.testA_nonneg _,h.pair_ratio.1,h.pair_ratio.2⟩

def tripleAttempt (h : Range c) (hn : 4 ≤ n) (B : TripleMask ν c) :
    Attempt ν (terminal n) (initial n) :=
  ⟨3,_,triple S hn,B,testB c n,h.testB_nonneg _,h.triple_ratio.1,h.triple_ratio.2⟩

lemma Range.admissible (h : Range c) (hn : 4 ≤ n) (A : PairMask ν c) (B : TripleMask ν c) :
    Admissible (P c n) (slots c n) (pairAttempt h hn A) (tripleAttempt h hn B) := by
  refine Admissible.of_prices (h.p_pos _) (h.test_capacity hn) ?_ (h.mass n).total
  intro k
  have r : (tripleAttempt h hn B).paid k ≤ slots c n k := by
    change (if k = (triple S hn).idx then testB c n else 0) *
      (1 - v c / P c 3) ≤ slots c n k
    split
    · next e =>
      subst k
      rw [slots,triple_val,show n-(n-3) = 3 by omega]
      exact h.triple_success hn
    · rw [zero_mul]
      exact h.nonneg _ _
  by_cases g : n = 4 ∧ k = (pair S hn).idx
  · have w : k ≠ (triple S hn).idx := by
      intro e
      have u := congrArg Fin.val (g.2.symm.trans e)
      rw [pair_val,triple_val] at u
      omega
    have d : (tripleAttempt h hn B).paid k = 0 := by
      change (if k = (triple S hn).idx then testB c n else 0) * (1 - v c / P c 3) = 0
      rw [ite_eq_right w,zero_mul]
    rw [d,add_zero]
    change (if k = (pair S hn).idx then testA c n else 0) *
      (1 - u c / P c 2) ≤ slots c n k
    rw [ite_eq_left g.2,slots,g.2,pair_val]
    exact h.pair_success hn
  have d : (pairAttempt h hn A).paid k = 0 := by
    change (if k = (pair S hn).idx then testA c n else 0) * (1 - u c / P c 2) = 0
    by_cases e : k = (pair S hn).idx
    · rw [ite_eq_left e,testA,ite_eq_right (fun w => g ⟨w,e⟩),zero_mul]
    · rw [ite_eq_right e,zero_mul]
  rw [d,zero_add]
  exact r

def LeftLaw (A : PairMask ν c) (T : Outputs S n) : Prop :=
  ∀ U, MeasurableSet U → outcome ν (P c n) T.f U =
    target ν (slots c n) (initial n) U +
      ((if n = 2 then P c 2 else 0) - testA c n) * A.excessIntegral U

def RightLaw (B : TripleMask ν c) (T : Outputs S n) : Prop :=
  ∀ U, MeasurableSet U → outcome ν (P c n) T.g U =
    target ν (slots c n) (terminal n) U +
      ((if n = 3 then P c 3 else 0) - testB c n) * B.excessIntegral U

variable [StandardBorelSpace S] [IsProbabilityMeasure ν] [NullSingletonClass ν]

lemma Range.high_layer (h : Range c) (hn : 4 ≤ n) (A : PairMask ν c) (B : TripleMask ν c) :
    ∃ T : Outputs S n, LeftLaw A T ∧ RightLaw B T := by
  obtain ⟨T,f,g⟩ := trial_layer (h.admissible hn A B) (by omega)
    ((left_slot c n).trans (h.axes hn).1) ((right_slot c n).trans (h.axes hn).2)
  refine ⟨T,fun U hu => ?_,fun U hu => ?_⟩
  · rw [ite_eq_right (show n ≠ 2 by omega),zero_sub,neg_mul,← sub_eq_add_neg]
    exact f U hu
  · rw [ite_eq_right (show n ≠ 3 by omega),zero_sub,neg_mul,← sub_eq_add_neg]
    exact g U hu

lemma Range.pair_layer (h : Range c) (ν : Measure S) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] :
    ∃ (T : Outputs S 2) (A : PairMask ν c), LeftLaw A T ∧ ∀ B : TripleMask ν c, RightLaw B T := by
  have l : slots c 2 (initial 2).all = u c := by
    rw [left_slot,h.corner_formula (by decide) (by decide)]
    rfl
  have r : slots c 2 (terminal 2).all = 0 := by
    rw [right_slot,h.corner_formula (by decide) (by decide)]
    rfl
  obtain ⟨T,A,f,g⟩ := endpoint_left ν (h.mass 2) (by decide) l h.pair_ratio.2.le r
  refine ⟨T,A,fun U hu => ?_,fun _ U hu => ?_⟩
  · simpa [testA] using f U hu
  · simpa [testB] using g U hu

lemma Range.triple_layer (h : Range c) (ν : Measure S) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] :
    ∃ (T : Outputs S 3) (B : TripleMask ν c), RightLaw B T ∧ ∀ A : PairMask ν c, LeftLaw A T := by
  have l : slots c 3 (initial 3).all = 0 := by
    rw [left_slot,h.corner_formula (by decide) (by decide)]
    rfl
  have r : slots c 3 (terminal 3).all = v c := by
    rw [right_slot,h.corner_formula (by decide) (by decide)]
    rfl
  obtain ⟨T,B,f,g⟩ := endpoint_right ν (h.mass 3) (by decide) r h.triple_ratio.2.le l
  refine ⟨T,B,fun U hu => ?_,fun _ U hu => ?_⟩
  · simpa [testB] using g U hu
  · simpa [testA] using f U hu

omit [StandardBorelSpace S] [IsProbabilityMeasure ν] [NullSingletonClass ν] in
lemma Range.tiny_target (h : Range c) (ν : Measure S) (hn : n ≤ 1) (L : Side n)
    (U : Set (Cloud S)) :
    target ν (slots c n) L U = P c n * base ν U (L.size (initial n).all) := by
  have vi : (initial n).all.val = n := (initial n).all_size
  have si : slots c n (initial n).all = P c n := by
    rw [left_slot,h.corner_formula (by omega) (by decide)]
    interval_cases n <;> norm_num [P,lowEntry,expTerm,Nat.factorial]
    ring
  unfold target
  rw [Finset.sum_eq_single (initial n).all]
  · rw [si]
  · intro k _ hk
    have r : k.val ≠ n := fun e => hk (Fin.ext (e.trans vi.symm))
    have w : slots c n k = 0 := by
      rw [slots,show k.val = 0 by omega,show n-0 = 1 by omega,
        h.corner_formula (by decide) (by decide)]
      rfl
    rw [w,zero_mul]
  · simp

omit [NullSingletonClass ν] in
lemma Range.tiny_layer (h : Range c) (hn : n ≤ 1) (A : PairMask ν c) (B : TripleMask ν c) :
    LeftLaw A (trivialLayer S n) ∧ RightLaw B (trivialLayer S n) := by
  constructor
  · intro U _
    rw [h.tiny_target ν hn,ite_eq_right (show n ≠ 2 by omega),testA,ite_eq_right (by omega),
      sub_zero,zero_mul,add_zero,(initial n).all_size]
    rfl
  · intro U _
    rw [h.tiny_target ν hn,ite_eq_right (show n ≠ 3 by omega),testB,ite_eq_right (by omega),
      sub_zero,zero_mul,add_zero,(initial_terminal n).all_zero]
    simp [trivialLayer,outcome,PoissonGroups.base,score,sample_empty]

theorem Range.layers (h : Range c) (ν : Measure S)
    [IsProbabilityMeasure ν] [NullSingletonClass ν] :
    ∃ (A : PairMask ν c) (B : TripleMask ν c) (T : ∀ n, Outputs S n),
      ∀ n, LeftLaw A (T n) ∧ RightLaw B (T n) := by
  obtain ⟨T₂,A,f₂,g₂⟩ := h.pair_layer ν
  obtain ⟨T₃,B,g₃,f₃⟩ := h.triple_layer ν
  have all (n : ℕ) : ∃ T : Outputs S n, LeftLaw A T ∧ RightLaw B T := by
    by_cases hi : 4 ≤ n
    · exact h.high_layer hi A B
    by_cases e : n = 3
    · subst n
      exact ⟨T₃,f₃ A,g₃⟩
    by_cases u : n = 2
    · subst n
      exact ⟨T₂,f₂,g₂ B⟩
    exact ⟨_,h.tiny_layer (by omega : n ≤ 1) A B⟩
  choose T t using all
  exact ⟨A,B,T,t⟩

end Upper
end FinitePoissonSplitting
