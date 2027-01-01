module

public import MidPlan
public import LowShift

@[expose] public section

/-! # The singleton region and the deterministic two-point layer -/
open MeasureTheory Set Filter Function IIDCloud PoissonGroups Real
noncomputable section
namespace FinitePoissonSplitting
namespace Mid
open Trial

open Minimum (Region)
variable {S : Type*} [MeasurableSpace S] {ν : Measure S} {t : ℝ} {n : ℕ}

lemma left_slot (M : Table) (n : ℕ) : slice M n (initial n).all = M n 0 := by
  rw [slice,show (initial n).all.val = n from (initial n).all_size,Nat.sub_self]

lemma right_slot (M : Table) (n : ℕ) : slice M n (terminal n).all = M 0 n := by
  rw [slice,show (terminal n).all.val = 0 from (initial_terminal n).swap.all_zero,Nat.sub_zero]

def red (t : ℝ) := u t / t

lemma Segment.red_eq (h : Segment t) : t * red t = u t := mul_div_cancel₀ _ h.tp.ne'

lemma Segment.blue_eq (h : Segment t) : t * (1 - red t) = v t := by
  rw [mul_sub,mul_one,h.red_eq,u]
  ring

def leftErr (ν : Measure S) (t : ℝ) (F : Outputs S n) (U : Set (Cloud S)) :=
  outcome ν (expTerm t n) F.f U - target ν (slice (table t) n) (initial n) U

def rightErr (ν : Measure S) (t : ℝ) (F : Outputs S n) (U : Set (Cloud S)) :=
  outcome ν (expTerm t n) F.g U - target ν (slice (table t) n) (terminal n) U

variable [StandardBorelSpace S] (ν : Measure S) [IsProbabilityMeasure ν] [NullSingletonClass ν]

theorem one (h : Segment t) :
    ∃ (F : Outputs S 1) (M : Region ν (red t)), ∀ U, MeasurableSet U →
      leftErr ν t F U = t*M.bias U ∧ rightErr ν t F U = -t*M.bias U := by
  have m := h.mass 1
  obtain ⟨D,r⟩ := realize ν (m.batch S)
  have l : slice (table t) 1 (initial 1).all = t*red t := by
    rw [left_slot,h.red_eq]
    exact (axes t).2.1
  have q : slice (table t) 1 (terminal 1).all = t*(1-red t) := by
    rw [right_slot,h.blue_eq]
    exact (axes t).2.2.1
  have u₀ : ∫ z, hit (D.event (initial 1).all) z ∂iid ν 1 = red t := by
    have p := r.full_weight (k := (initial 1).all) (u := t*red t) (fun _ => l)
      (fun _ => 1) ⟨measurable_const,fun _ => by simp,0,fun _ _ _ => rfl⟩
    simp [expTerm_one] at p
    exact p.resolve_right h.tp.ne'
  let M : Region ν (red t) := ⟨D.event (initial 1).all,D.event_meas _,u₀⟩
  have c : ∀ᵐ z ∂iid ν 1, hit (D.event (terminal 1).all) z =
      1 - hit (D.event (initial 1).all) z := by
    apply event_complement (by decide)
    intro i _ _ _
    fin_cases i <;> decide
  refine ⟨realized D,M,fun U hu => ?_⟩
  have p := m.ordinary r (initial_terminal 1) sample hu
  have w := m.ordinary r (initial_terminal 1).swap (fun _ => ∅) hu
  simp only [leftErr,rightErr,realized]
  rw [p,w,event_const c hu,l,q,expTerm_one,D.cell_all _ _ hu]
  unfold Region.bias
  dsimp only [M]
  constructor <;> ring

omit [NullSingletonClass ν] in
lemma full_layer (hn : n = 0 ∨ n = 2) (t : ℝ) (U : Set (Cloud S)) :
    leftErr ν t (trivialLayer S n) U = 0 ∧ rightErr ν t (trivialLayer S n) U = 0 := by
  have full (L : Side n) : target ν (slice (table t) n) L U =
      expTerm t n * base ν U (L.size (initial n).all) := by
    rw [target,Finset.sum_eq_single (initial n).all]
    · rw [left_slot]
      rcases hn with rfl|rfl
      · rw [(axes t).1,expTerm_zero]
      · rw [(axes t).2.2.2.1]
    · intro k _ hk
      have v : k.val ≠ n := fun e => hk (Fin.ext (e.trans (initial n).all_size.symm))
      rcases hn with rfl|rfl
      · omega
      have p : k.val = 0 ∨ k.val = 1 := by omega
      rw [slice]
      rcases p with l|l
      · rw [l,show 2-0 = 2 by rfl,(axes t).2.2.2.2.1,zero_mul]
      · rw [l,show 2-1 = 1 by rfl,(axes t).2.2.2.2.2.1,zero_mul]
    · simp
  rw [leftErr,rightErr,full,full,(initial n).all_size,(initial_terminal n).all_zero]
  simp [trivialLayer,outcome,PoissonGroups.base,score,sample_empty]

end Mid
end FinitePoissonSplitting
