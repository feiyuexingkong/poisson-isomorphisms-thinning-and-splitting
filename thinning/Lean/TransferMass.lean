module

public import TransferRows

@[expose] public section

/-!
# Pairwise transfers conserve each input row and eliminate all discrepancies
-/
open MeasureTheory Set Filter IIDCloud
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Tori
namespace CircleRows
open Rounding Bands TV Counts

variable {I : Type*} [Fintype I] {a b : ℝ}
local notation "m" => Fintype.card I

namespace Whole
variable (w : Whole I)

def flow (a : ℝ) (i j : I) (z : I → ℕ) : ℝ :=
  (if z = twins i j then coeff i j * w.correction a i j else 0) +
  (if z = twins j i then coeff j i * w.correction a i j else 0)

lemma flow_self (a : ℝ) (i : I) (z : I → ℕ) : w.flow a i i z = 0 := by
  simp [flow,correction]

lemma flow_reverse (a : ℝ) (i j : I) (z : I → ℕ) :
    w.flow a j i z = -w.flow a i j z := by
  rw [flow,flow,w.correction_symm]
  split_ifs <;> ring

lemma flow_pair (a : ℝ) {i j : I} (h : i ≠ j) :
    w.flow a i j (twins i j) = coeff i j * w.correction a i j ∧
    w.flow a i j (twins j i) = coeff j i * w.correction a i j := by
  simp [flow,twins_ne h,twins_ne h.symm]

lemma flow_witness {i j : I} {z : I → ℕ} (t : w.flow a i j z ≠ 0) :
    i ≠ j ∧ (z = twins i j ∨ z = twins j i) ∧ support z = {i,j} := by
  have h : i ≠ j := by rintro rfl; exact t (w.flow_self _ _ _)
  have q : z = twins i j ∨ z = twins j i := by
    by_contra! p
    simp [flow,p.1,p.2] at t
  refine ⟨h,q,?_⟩
  rcases q with rfl|rfl
  · exact twins_support _ _
  · rw [twins_support,Finset.pair_comm]

lemma flow_sum (a : ℝ) (i j : I) :
    HasSum (w.flow a i j) (w.correction a i j) := by
  by_cases h : i = j
  · subst j
    rw [show w.flow a i i = fun _ => 0 from funext (w.flow_self a i)]
    simp [correction]
  have s := (hasSum_ite_eq (twins i j) (coeff i j * w.correction a i j)).add
    (hasSum_ite_eq (twins j i) (coeff j i * w.correction a i j))
  rw [← add_mul,coeff_add h,one_mul] at s
  exact s

def net (a : ℝ) (i : I) (z : I → ℕ) := ∑ j, w.flow a i j z

lemma net_sum (a : ℝ) (i : I) : HasSum (w.net a i) (-w.discrepancy a i) := by
  rw [← w.correction_sum]
  exact hasSum_sum (f := w.flow a i) (fun j _ => w.flow_sum a i j)

lemma net_zero (a : ℝ) (z : I → ℕ) : ∑ i, w.net a i z = 0 := by
  have q : ∑ i, w.net a i z = -∑ i, w.net a i z := by
    unfold net
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => w.flow_reverse a i j z
  linarith only [q]

lemma net_single {i j : I} {z : I → ℕ} (t : w.flow a i j z ≠ 0) :
    w.net a i z = w.flow a i j z := by
  obtain ⟨h,_,q⟩ := w.flow_witness t
  apply Finset.sum_eq_single_of_mem j (Finset.mem_univ _)
  intro k _ nk
  by_contra p
  obtain ⟨g,_,e⟩ := w.flow_witness p
  have l : k ∈ ({i,j} : Finset I) := by rw [← q,e]; simp
  simp [g.symm,nk] at l

lemma net_flat (a : ℝ) {z : I → ℕ} (h : flat z) (i : I) : w.net a i z = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  by_contra t
  obtain ⟨_,p,_⟩ := w.flow_witness t
  have r (k l : I) (e : z = twins k l) : False := by
    have w' := h k
    rw [e,twins_left] at w'
    contradiction
  exact p.elim (r _ _) (r _ _)

lemma net_off (a : ℝ) {z : I → ℕ} {i : I} (h : z i = 0) : w.net a i z = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  by_contra t
  have q := (w.flow_witness t).2.2
  have p : i ∈ support z := by rw [q]; simp
  simp [support_iff,h] at p

lemma net_capacity (ha : Low m a b) (z : I → ℕ) (i : I) :
    0 ≤ free a b z * share z i + w.net a i z := by
  by_cases q : ∀ j, w.flow a i j z = 0
  · rw [net,Finset.sum_eq_zero (fun j _ => q j),add_zero]
    exact mul_nonneg (ha.free_nonneg _) (share_nonneg _ _)
  push Not at q
  obtain ⟨j,q⟩ := q
  rw [w.net_single q]
  obtain ⟨h,e,_⟩ := w.flow_witness q
  have t := w.correction_le ha j i
  rw [w.correction_symm a i j] at t
  rcases e with rfl|rfl
  · rw [(twins_share h).1,(w.flow_pair a h).1]
    exact capacity ha h t
  · rw [(twins_share h.symm).2,(w.flow_pair a h).2]
    exact capacity ha h.symm t

end Whole

end CircleRows
end Tori
end EquivariantThinning
