module

public import TiltPlan
public import TrialSum

@[expose] public section

/-! # The layers of the asymmetric upper construction -/
open MeasureTheory Set Filter Function Real IIDCloud PoissonGroups EquivariantThinning.Cube
noncomputable section
namespace FinitePoissonSplitting
namespace Tilt
open Trial Lower

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} {n : ℕ} {a b : ℝ}

lemma left_slot (a b : ℝ) (n : ℕ) : slice (table a b) n (initial n).all = table a b n 0 := by
  have h : (initial n).all.val = n := (initial n).all_size
  rw [slice,h,Nat.sub_self]

lemma right_slot (a b : ℝ) (n : ℕ) : slice (table a b) n (terminal n).all = table a b 0 n := by
  have h : (terminal n).all.val = 0 := (initial_terminal n).swap.all_zero
  rw [slice,h,Nat.sub_zero]

lemma Range.mass (h : Range a b) (n : ℕ) : ConstantMass (P a b n) (slice (table a b) n) where
  pos := h.ppos _
  nonneg _ := h.nonneg _ _
  total := ((initial_terminal n).fold (table a b)).trans (diagonal a b n)

abbrev PairMask (ν : Measure S) (a b : ℝ) := Mask ν 2 (u a b / P a b 2)
abbrev TripleMask (ν : Measure S) (a b : ℝ) := Mask ν 3 (v b / P a b 3)

def pairAttempt (h : Range a b) (hn : 4 ≤ n) (A : PairMask ν a b) :
    Attempt ν (initial n) (terminal n) :=
  ⟨2,_,pair S hn,A,testA a b n,h.testA_nonneg _,h.pair_ratio.1,h.pair_ratio.2⟩

def tripleAttempt (h : Range a b) (hn : 4 ≤ n) (B : TripleMask ν a b) :
    Attempt ν (terminal n) (initial n) :=
  ⟨3,_,triple S hn,B,testB a b n,h.testB_nonneg _,h.triple_ratio.1,h.triple_ratio.2⟩

lemma Range.admissible (h : Range a b) (hn : 4 ≤ n) (A : PairMask ν a b) (B : TripleMask ν a b) :
    Admissible (P a b n) (slice (table a b) n) (pairAttempt h hn A) (tripleAttempt h hn B) := by
  refine Admissible.of_prices (h.ppos _) (h.test_capacity hn) ?_ (h.mass n).total
  intro k
  have r : (tripleAttempt h hn B).paid k ≤ slice (table a b) n k := by
    change (if k = (triple S hn).idx then testB a b n else 0) *
      (1 - v b / P a b 3) ≤ slice (table a b) n k
    split
    · next e =>
      subst k
      rw [slice,triple_val,show n-(n-3) = 3 by omega]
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
      change (if k = (triple S hn).idx then testB a b n else 0) * (1 - v b / P a b 3) = 0
      rw [ite_eq_right w,zero_mul]
    rw [d,add_zero]
    change (if k = (pair S hn).idx then testA a b n else 0) *
      (1 - u a b / P a b 2) ≤ slice (table a b) n k
    rw [ite_eq_left g.2,slice,g.2,pair_val]
    exact h.pair_success hn
  have d : (pairAttempt h hn A).paid k = 0 := by
    change (if k = (pair S hn).idx then testA a b n else 0) * (1 - u a b / P a b 2) = 0
    by_cases e : k = (pair S hn).idx
    · rw [ite_eq_left e,testA,ite_eq_right (fun w => g ⟨w,e⟩),zero_mul]
    · rw [ite_eq_right e,zero_mul]
  rw [d,zero_add]
  exact r

def LeftLaw (A : PairMask ν a b) (T : Outputs S n) : Prop :=
  ∀ U, MeasurableSet U → outcome ν (P a b n) T.f U =
    target ν (slice (table a b) n) (initial n) U +
      ((if n = 2 then P a b 2 else 0) - testA a b n) * A.excessIntegral U

def RightLaw (B : TripleMask ν a b) (T : Outputs S n) : Prop :=
  ∀ U, MeasurableSet U → outcome ν (P a b n) T.g U =
    target ν (slice (table a b) n) (terminal n) U +
      ((if n = 3 then P a b 3 else 0) - testB a b n) * B.excessIntegral U

variable [StandardBorelSpace S] [IsProbabilityMeasure ν] [NullSingletonClass ν]

lemma Range.high_layer (h : Range a b) (hn : 4 ≤ n) (A : PairMask ν a b) (B : TripleMask ν a b) :
    ∃ T : Outputs S n, LeftLaw A T ∧ RightLaw B T := by
  obtain ⟨T,f,g⟩ := trial_layer (h.admissible hn A B) (by omega)
    (by rw [left_slot]; exact (high_axes a b hn).1)
    (by rw [right_slot]; exact (high_axes a b hn).2)
  refine ⟨T,fun U hu => ?_,fun U hu => ?_⟩
  · rw [ite_eq_right (show n ≠ 2 by omega),zero_sub,neg_mul,← sub_eq_add_neg]
    exact f U hu
  · rw [ite_eq_right (show n ≠ 3 by omega),zero_sub,neg_mul,← sub_eq_add_neg]
    exact g U hu

lemma Range.pair_layer (h : Range a b) (ν : Measure S) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] :
    ∃ (T : Outputs S 2) (A : PairMask ν a b), LeftLaw A T ∧ ∀ B : TripleMask ν a b, RightLaw B T := by
  have l : slice (table a b) 2 (initial 2).all = u a b := by
    rw [left_slot,axes_left]
    rfl
  have r : slice (table a b) 2 (terminal 2).all = 0 := by
    rw [right_slot,axes_right]
    rfl
  obtain ⟨T,A,f,g⟩ := endpoint_left ν (h.mass 2) (by decide) l h.pair_ratio.2.le r
  refine ⟨T,A,fun U hu => ?_,fun _ U hu => ?_⟩
  · simpa [testA] using f U hu
  · simpa [testB] using g U hu

lemma Range.triple_layer (h : Range a b) (ν : Measure S) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] :
    ∃ (T : Outputs S 3) (B : TripleMask ν a b), RightLaw B T ∧ ∀ A : PairMask ν a b, LeftLaw A T := by
  have l : slice (table a b) 3 (initial 3).all = 0 := by
    rw [left_slot,axes_left]
    rfl
  have r : slice (table a b) 3 (terminal 3).all = v b := by
    rw [right_slot,axes_right]
    rfl
  obtain ⟨T,B,f,g⟩ := endpoint_right ν (h.mass 3) (by decide) r h.triple_ratio.2.le l
  refine ⟨T,B,fun U hu => ?_,fun _ U hu => ?_⟩
  · simpa [testB] using g U hu
  · simpa [testA] using f U hu

omit [NullSingletonClass ν] in
lemma tiny_layer (hn : n ≤ 1) (A : PairMask ν a b) (B : TripleMask ν a b) :
    LeftLaw A (trivialLayer S n) ∧ RightLaw B (trivialLayer S n) := by
  have e (U : Set (Cloud S)) := tiny_outputs (ν := ν) hn _ (a := a) (b := b) (diagonal a b n)
    (fun _ => (axes a b).2.2.1) U
  constructor
  · intro U _
    rw [ite_eq_right (show n ≠ 2 by omega),testA,ite_eq_right (by omega),
      sub_zero,zero_mul,add_zero]
    exact (e U).1
  · intro U _
    rw [ite_eq_right (show n ≠ 3 by omega),testB,ite_eq_right (by omega),
      sub_zero,zero_mul,add_zero]
    exact (e U).2

theorem Range.layers (h : Range a b) (ν : Measure S)
    [IsProbabilityMeasure ν] [NullSingletonClass ν] :
    ∃ (A : PairMask ν a b) (B : TripleMask ν a b) (T : ∀ n, Outputs S n),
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
    exact ⟨_,tiny_layer (by omega : n ≤ 1) A B⟩
  choose T t using all
  exact ⟨A,B,T,t⟩

theorem Range.admits (h : Range a b) (ν : Measure S)
    [IsProbabilityMeasure ν] [NullSingletonClass ν] : Admits ν a b := by
  have m : Margins a b (table a b) := ⟨h.apos,h.bpos,h.nonneg,h.row,h.col⟩
  obtain ⟨A,B,T,r⟩ := h.layers ν
  refine m.admits T (fun U hu => ?_) (fun U hu => ?_)
  · have e := ((Upper.single_sum 2 (P a b 2)).sub h.testA_sum).mul_right (A.excessIntegral U)
    rw [sub_self,zero_mul] at e
    refine e.congr_fun fun n => ?_
    change outcome ν (P a b n) (T n).f U - _ = _
    rw [(r n).1 U hu,add_sub_cancel_left]
  · have e := ((Upper.single_sum 3 (P a b 3)).sub h.testB_sum).mul_right (B.excessIntegral U)
    rw [sub_self,zero_mul] at e
    refine e.congr_fun fun n => ?_
    change outcome ν (P a b n) (T n).g U - _ = _
    rw [(r n).2 U hu,add_sub_cancel_left]

end Tilt
end FinitePoissonSplitting
