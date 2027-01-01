module

public import VectorSingleton

@[expose] public section

/-!
# Combining the designated target and all eligible singleton outputs on a repeated row
-/
open MeasureTheory Set Filter
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Tori
namespace Family
open Cube EquivariantThinning.Ordering IIDCloud

variable {I S : Type*} [Fintype I] [MeasurableSpace S]
variable (F : Family I S)

open Rounding CircleRows Pair
variable {a b : ℝ} {z y : I → ℕ} {i : I} {v : I → ℝ}

def high (b : ℝ) (B : Set (Cloud S)) : (I → ℕ) → ℝ :=
  Function.extend reserved (fun y : Many I =>
    CircleRows.weight b y.val * (F.conditional y.val).real (F.merge ⁻¹' B)) 0

lemma high_eq (b : ℝ) (B : Set (Cloud S)) (y : Many I) :
    F.high b B (reserved y) =
      CircleRows.weight b y.val * (F.conditional y.val).real (F.merge ⁻¹' B) :=
  reservation_injective.extend_apply _ _ _

lemma high_off (b : ℝ) (B : Set (Cloud S)) (e : z ∉ range reserved) :
    F.high b B z = 0 := Function.extend_apply' _ _ _ e

lemma choose_drop (h : ¬flat z) (b : ℝ) :
    ∃ y i, 0 < y i ∧ z = duplicate y i ∧
      ∀ B, F.high b B z = booked b z * (F.conditional y).real (F.merge ⁻¹' B) := by
  by_cases q : z ∈ range reserved
  · obtain ⟨u,rfl⟩ := q
    exact ⟨u.val,chooseLabel u,choose_pos u,rfl,fun B => by rw [F.high_eq,booked_eq]⟩
  unfold flat at h
  push Not at h
  obtain ⟨i,t⟩ := h
  let y (j : I) := if j = i then z i - 1 else z j
  refine ⟨y,i,by simp [y]; omega,?_,fun B => by rw [F.high_off b B q,booked_zero b q,zero_mul]⟩
  funext j
  by_cases e : j = i
  · subst j
    simp [duplicate,y]
    omega
  simp [duplicate,y,e]

def earns (v : I → ℝ) (B : Set (Cloud S)) :=
  ∑ i, v i * (F.comp i).real (single ⁻¹' B)

def Correct (a b : ℝ) (z : I → ℕ) (v : I → ℝ) (L : Routing I S) : Prop :=
  F.VectorRule L ∧ ∀ B, MeasurableSet B → ∅ ∉ B →
    CircleRows.weight a z * (F.conditional z).real (L ⁻¹' B) =
      F.high b B z + F.earns v B

variable [StandardBorelSpace S]

theorem repeated_rule (o : F.LocalOrders) (l : Low (Fintype.card I) a b)
    (h : Charge a b z v) (r : ¬flat z) : ∃ L, F.Correct a b z v L := by
  obtain ⟨y,i,p,rfl,t⟩ := F.choose_drop r b
  let z := duplicate y i
  have q (j) : y j = 0 → v j = 0 := by
    intro e
    have n : j ≠ i := by rintro rfl; exact p.ne' e
    exact h.member _ (by simp [duplicate,n,e])
  choose K m u using fun j => F.vector_weighted o y j (v j) (q j)
  obtain ⟨R⟩ := o.drop y i p
  let actions : Option I → Routing I S := fun j => j.elim F.merge K
  let pay : Option I → ℝ := fun j => j.elim (booked b z) v
  have ok (j) : F.VectorRule (actions j) := by
    cases j with
    | none => exact F.merge_rule
    | some j => exact m j
  have pos (j) : 0 ≤ pay j := by
    cases j with
    | some j => exact h.nonneg j
    | none =>
      change 0 ≤ booked b z
      by_cases e : z ∈ range reserved
      · obtain ⟨x,e⟩ := e
        rw [← e,booked_eq]
        exact CircleRows.weight_nonneg l.nonneg _
      rw [booked_zero _ e]
  have bound : ∑ j, pay j ≤ CircleRows.weight a z := by
    rw [Fintype.sum_option]
    exact h.bound
  obtain ⟨L,g,vL⟩ := R.mix (CircleRows.weight_pos l.card l.pos z) pos bound ok
  refine ⟨L,g,fun B mb e => ?_⟩
  rw [vL B mb e,Fintype.sum_option,t]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => u j B mb)

end Family
end Tori
end EquivariantThinning
