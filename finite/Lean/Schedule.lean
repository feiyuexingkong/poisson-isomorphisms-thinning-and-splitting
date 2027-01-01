module

public import TrialBooks

@[expose] public section

/-! # Marginal identities for an entire family of deterministic layers -/
open MeasureTheory Set Filter Function IIDCloud PoissonGroups EquivariantThinning.Cube
open UniversalPoisson.Codes
noncomputable section
namespace FinitePoissonSplitting
namespace Roles


open Trial
variable {S : Type*} [MeasurableSpace S] {ν : Measure S} {n i j : ℕ}
    {p q r : ℕ → ℝ} {t f g : Table} {w : ℕ → Window}

def delta (d : Source ν) (f : Table) (w : ℕ → Window) (U : Set (Cloud S)) (i j : ℕ) :=
  f i j * err d U i (w i)

def Rule (d : Source ν) (p : ℕ → ℝ) (t f : Table) (w : ℕ → Window)
    (n : ℕ) (F : LabelRule S n) :=
  ∀ U, MeasurableSet U →
    outcome ν (p n) F U - diag (fun i j => t i j * base ν U i) n =
      -(need (p n) (t n 0) * err d U n (w n)) + diag (delta d f w U) n

lemma need_zero {u : ℝ} : need 0 u = 0 := by unfold need; split <;> grind

lemma diag_zero {n : ℕ} (ht : ∀ i j, 0 ≤ t i j) (hz : diag t n = 0) {i j} (e : i+j=n) :
    t i j = 0 :=
  le_antisymm ((diag_ge ht i j).trans_eq (by rw [e,hz])) (ht i j)

lemma Rule.vacant (H : TableLaw p q r t) (hf : Credits p (rowEnd t) f)
    (b : ∀ i j, f i j ≤ t i j) (d : Source ν) (w : ℕ → Window) (z : p n = 0)
    (F : LabelRule S n) : Rule d p t f w n F := by
  intro U _
  have e (i) (h : i ∈ Finset.range (n+1)) : t i (n-i) = 0 :=
    diag_zero H.nonneg ((H.diagonal n).trans z) (by have := Finset.mem_range.mp h; omega)
  have u (i) (h : i ∈ Finset.range (n+1)) : f i (n-i) = 0 :=
    le_antisymm ((b _ _).trans_eq (e i h)) (hf.nonneg _ _)
  have a : diag (fun i j => t i j * base ν U i) n = 0 :=
    Finset.sum_eq_zero fun i hi => mul_eq_zero_of_left (e i hi) _
  have l : diag (delta d f w U) n = 0 :=
    Finset.sum_eq_zero fun i hi => mul_eq_zero_of_left (u i hi) _
  simp only [a,l,z,need_zero,outcome,zero_mul,sub_zero,neg_zero,add_zero]

lemma Rule.empty (H : TableLaw p q r t) (hf : Credits p (rowEnd t) f)
    (d : Source ν) (w : ℕ → Window)
    (F : LabelRule S 0) (e : ∀ x, F x = ∅) : Rule d p t f w 0 F := by
  intro U _
  simp [outcome,e,PoissonGroups.base,score,sample_empty,diag,delta,hf.axis,H.p0,need]

namespace Plan
variable (C : Plan p q r t f g)
include C

lemma success_all (i j) : f i j + g i j ≤ t i j := by
  by_cases a : 0 < f i j
  · obtain ⟨hi,hj,_⟩ := C.toTableLaw.starts C.left a
    exact C.success i j (by omega) hj
  by_cases b : 0 < g i j
  · obtain ⟨hj,hi,_⟩ := C.toTableLaw.swap.starts C.right (i := j) (j := i) b
    exact C.success i j hi (by omega)
  linarith [C.nonneg i j]

lemma left_bound (i j) : f i j ≤ t i j := by
  have h : 0 ≤ g i j := C.right.nonneg j i
  linarith [C.success_all i j]

lemma right_bound (j i) : g i j ≤ t i j := by
  linarith [C.success_all i j,C.left.nonneg i j]

lemma layer_rules [StandardBorelSpace S] [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (d : Source ν) (n : ℕ) :
    ∃ T : Outputs S n, Rule d p t f C.toTableLaw.lower n T.f ∧
      Rule d p (fun j i => t i j) (fun j i => g i j) C.toTableLaw.upper n T.g := by
  by_cases hn : n = 0
  · subst n
    exact ⟨trivialLayer S 0,Rule.empty C.toTableLaw C.left _ _ _ sample_empty,
      Rule.empty C.toTableLaw.swap C.right _ _ _ (fun _ => rfl)⟩
  rcases (C.p_nonneg n).eq_or_lt with hz|hp
  · exact ⟨trivialLayer S n,Rule.vacant C.toTableLaw C.left C.left_bound _ _ hz.symm _,
      Rule.vacant C.toTableLaw.swap C.right C.right_bound _ _ hz.symm _⟩
  let D := C.layer (Nat.pos_of_ne_zero hn) hp
  obtain ⟨F,h⟩ := D.performs d
  refine ⟨realized F,?_,?_⟩
  · intro U hu
    rw [← (initial_terminal n).fold (fun i j => t i j * base ν U i),
      ← (initial_terminal n).fold (delta d f C.toTableLaw.lower U)]
    have u := Layer.left_error h hu
    have e : D.t (tail n) = t n 0 := by
      change t _ (n-(tail n).val) = _
      rw [tail_val,Nat.sub_self]
    rw [e] at u
    exact u
  · intro U hu
    rw [← (initial_terminal n).swap.fold (fun j i => t i j * base ν U j),
      ← (initial_terminal n).swap.fold (delta d (fun j i => g i j) C.toTableLaw.upper U)]
    have u := Layer.right_error h hu
    have e : D.t (head n) = t 0 n := by
      change t (head n).val (n-(head n).val) = _
      rw [head_val,Nat.sub_zero]
    rw [e] at u
    exact u

end Plan

end Roles
end FinitePoissonSplitting
