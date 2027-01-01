module

public import MidThree

@[expose] public section

/-! # All higher layers jointly cancel the error of the triple endpoint -/
open MeasureTheory Set Filter Function IIDCloud PoissonGroups Real
noncomputable section
namespace FinitePoissonSplitting
namespace Mid
open Trial

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} {t : ℝ} {n : ℕ}

def tripleLeft (S : Type*) (hn : 4 ≤ n) : Candidate S (initial n) (terminal n) 3 := by
  let k : Slot n := ⟨3,by omega⟩
  let e : Port 3 n := (initial n).port k
  let y : Fin n := ⟨n-1,by omega⟩
  let σ : Perm n := Equiv.swap (e 2) y
  refine ⟨k,e,rfl,fun _ => rfl,(initial_terminal n).apart k,σ,?_,?_⟩
  · have t : σ (e 2) = y := Equiv.swap_apply_left _ _
    refine hide_initial (e.trans σ.toEmbedding) (i := 2) ?_
    change (σ (e 2)).val = _
    rw [t]
  · have f : e 0 ≠ y := by
      intro w
      have : 0 = n-1 := congrArg Fin.val w
      omega
    have t : σ (e 0) = e 0 :=
      Equiv.swap_apply_of_ne_of_ne (e.injective.ne (by decide)) f
    refine hide_terminal (e.trans σ.toEmbedding) (i := 0) ?_
    change (σ (e 0)).val = _
    rw [t]
    rfl

lemma left_size (S : Type*) (hn : 4 ≤ n) : (tripleLeft S hn).idx.val = 3 := rfl

def pay (h : Segment t) (hn : 4 ≤ n) (B : Test ν t) :
    Attempt ν (initial n) (terminal n) :=
  ⟨3,_,tripleLeft S hn,B,reserve t n,(h.capacity _).1,h.frac.1,h.frac.2⟩

def noneRight (h : Segment t) (hn : 4 ≤ n) (B : Test ν t) :
    Attempt ν (terminal n) (initial n) :=
  ⟨3,_,triple S hn,B,0,le_rfl,h.frac.1,h.frac.2⟩

lemma admissible (h : Segment t) (hn : 4 ≤ n) (B : Test ν t) :
    Admissible (expTerm t n) (slice (table t) n) (pay h hn B) (noneRight h hn B) := by
  refine Admissible.of_prices (h.ppos _) (by
    change reserve t n + 0 ≤ expTerm t n
    rw [add_zero]
    exact (h.capacity _).2) ?_ (h.mass n).total
  intro k
  have e : (noneRight h hn B).paid k = 0 := by
    rw [Attempt.paid,Attempt.take]
    split <;> exact zero_mul _
  rw [e,add_zero]
  change (if k = (tripleLeft S hn).idx then reserve t n else 0) *
    (1 - d t / expTerm t 3) ≤ slice (table t) n k
  split
  · next p =>
    subst k
    rw [slice,left_size]
    exact h.success n
  rw [zero_mul]
  exact (h.mass n).nonneg _

variable [StandardBorelSpace S] [IsProbabilityMeasure ν] [NullSingletonClass ν]

theorem high (h : Segment t) (hn : 4 ≤ n) (B : Test ν t) :
    ∃ F : Outputs S n, ∀ U, MeasurableSet U →
      leftErr ν t F U = -reserve t n * B.excessIntegral U ∧ rightErr ν t F U = 0 := by
  obtain ⟨F,p,q⟩ := trial_layer (admissible h hn B) (by omega)
    (by rw [left_slot]; exact (high_axes t hn).1)
    (by rw [right_slot]; exact (high_axes t hn).2)
  refine ⟨F,fun U hu => ?_⟩
  rw [leftErr,rightErr,p U hu,q U hu]
  change _ - reserve t n * B.excessIntegral U - _ = _ ∧ _ - 0*B.excessIntegral U - _ = _
  constructor <;> ring

end Mid
end FinitePoissonSplitting
