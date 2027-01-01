module

public import TrialIntegral

@[expose] public section

/-! # Turning the two trials into complete deterministic layers -/
open MeasureTheory Set Filter Function IIDCloud PoissonGroups EquivariantThinning.Cube
noncomputable section
namespace FinitePoissonSplitting
namespace Trial

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} {n : ℕ} {P : ℝ}
  {L R : Side n} {t : Slot n → ℝ} {U : Set (Cloud S)}

structure Outputs (S : Type*) [MeasurableSpace S] (n : ℕ) where
  f : LabelRule S n
  g : LabelRule S n
  fr : Row ∅ f
  gr : Row ∅ g
  part : ∀ x, Allocated (sample x) (f x) (g x)

def trivialLayer (S : Type*) [MeasurableSpace S] [MeasurableEq S] (n : ℕ) :
    Outputs S n :=
  ⟨sample,fun _ => ∅,Row.keep,Row.erase,fun _ => Allocated.keep _⟩

def realized [MeasurableEq S] (D : Decision ν ∅ n (Slot n)) : Outputs S n :=
  ⟨D.respond (initial n) sample,D.respond (terminal n) (fun _ => ∅),
    D.respond_row _ _ Row.keep,D.respond_row _ _ Row.erase,D.respond_pair (initial_terminal n)⟩

def target (ν : Measure S) (t : Slot n → ℝ) (L : Side n) (U : Set (Cloud S)) :=
  ∑ k, t k * base ν U (L.size k)

def outcome (ν : Measure S) (P : ℝ) (f : LabelRule S n) (U : Set (Cloud S)) :=
  P * ∫ x, hit U (f x) ∂iid ν n

namespace Admissible
variable {A : Attempt ν L R} {B : Attempt ν R L} (h : Admissible P t A B)
  {D : Decision ν ∅ n (Slot n)}

lemma flip_law (r : Implements h.batch D) : Implements h.swap.batch D := by
  constructor
  intro k π f hf
  rw [r.law _ _ _ hf]
  exact integral_congr_ae (ae_of_all _ fun x => congrArg (· * f x) (weight_swap _ _))

include h in
lemma take_zero {k : Slot n} (hz : t k = 0) : A.take k = 0 := by
  have m : A.paid k = 0 := by linarith [A.paid_nonneg k,B.paid_nonneg k,h.cell k]
  exact (mul_eq_zero.mp m).resolve_right (sub_pos.mpr A.lt).ne'

variable [MeasurableEq S] [IsProbabilityMeasure ν]

theorem integrated_cell (H : Partners L R) (r : Implements h.batch D) (hn : 0 < n)
    (zL : t L.all = 0) (zR : t R.all = 0) (hu : MeasurableSet U) (k : Slot n) :
    P * D.cell L U k = t k * base ν U (L.size k) - A.take k * A.mask.excessIntegral U := by
  by_cases v : (R.size k).val = 0
  · have e := H.eq_all v
    subst k
    rw [r.zero_cell L hu hn (h.off zL),h.take_zero zL,zL,mul_zero,zero_mul,zero_mul,sub_zero]
  have hr := Nat.pos_of_ne_zero v
  rw [r.proper_cell H hu k hr]
  by_cases w : (L.size k).val = 0
  · have e := H.swap.eq_all w
    subst k
    simp only [h.off zR,h.take_zero zR,zR,zero_mul,integral_zero,sub_zero]
  exact h.weight_integral hu k (Nat.pos_of_ne_zero w) hr

variable [NullSingletonClass ν]

theorem response (H : Partners L R) (r : Implements h.batch D) (hn : 0 < n)
    (zL : t L.all = 0) (zR : t R.all = 0) (d : LabelRule S n) (hu : MeasurableSet U) :
    outcome ν P (D.respond L d) U = target ν t L U - A.price * A.mask.excessIntegral U := by
  rw [outcome,D.response_integral L U d hu,Finset.mul_sum]
  simp only [h.integrated_cell H r hn zL zR hu,Finset.sum_sub_distrib,← Finset.sum_mul,
    A.take_sum,target]

end Admissible

variable [StandardBorelSpace S] [IsProbabilityMeasure ν] [NullSingletonClass ν]

theorem trial_layer {A : Attempt ν (initial n) (terminal n)}
    {B : Attempt ν (terminal n) (initial n)} (h : Admissible P t A B)
    (hn : 0 < n) (zL : t (initial n).all = 0) (zR : t (terminal n).all = 0) :
    ∃ T : Outputs S n,
      (∀ U, MeasurableSet U → outcome ν P T.f U = target ν t (initial n) U -
        A.price * A.mask.excessIntegral U) ∧
      (∀ U, MeasurableSet U → outcome ν P T.g U = target ν t (terminal n) U -
        B.price * B.mask.excessIntegral U) := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨D,r⟩ := realize ν h.batch
  exact ⟨realized D,
    fun _ hu => h.response (initial_terminal n) r hn zL zR sample hu,
    fun _ hu => h.swap.response (initial_terminal n).swap (h.flip_law r) hn zR zL
      (fun _ => ∅) hu⟩

end Trial
end FinitePoissonSplitting
