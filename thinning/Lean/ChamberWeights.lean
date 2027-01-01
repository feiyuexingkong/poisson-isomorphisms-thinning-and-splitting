module

public import ChamberChoice

@[expose] public section

/-!
# Summing over all orderings without imposing uniform decisions
-/
open MeasureTheory Set Filter IIDCloud
open scoped Classical
noncomputable section
namespace EquivariantThinning.Tori.Late
open Cube EquivariantThinning.Ordering Repair

variable {I S : Type*} [Fintype I] [MeasurableSpace S] {n : ℕ}
variable (F : Family I S)

abbrev Kernel (I : Type*) (n : ℕ) := (Fin n → I) → Rows n → ℝ

abbrev Job (n : ℕ) := P n × Rows n

def due (K : Kernel I n) (l : Fin n → I) (j : Job n) := K (perm j.1 l) j.2

def task (j : Job n) : LabelRule S n := kept j.2 ∘ perm j.1

def selectedSet (j : Job n) := j.2.val.map j.1.toEmbedding

lemma mem_selected (j : Job n) (i) : i ∈ selectedSet j ↔ j.1.symm i ∈ j.2.val := by
  rw [selectedSet,Finset.mem_map]
  constructor
  · rintro ⟨x,h,rfl⟩
    simpa using h
  · exact fun h => ⟨_,h,j.1.apply_symm_apply _⟩

lemma task_meas [MeasurableEq S] (j : Job n) : Measurable (task (S := S) j) :=
  (kept_meas j.2).comp (meas_perm j.1)

lemma task_sub (l : Fin n → I) (j : Job n) (x : Fin n → S) (h : x ∈ F.cell l) :
    task j x ⊆ sample x := by
  have e := kept_subset (show Function.Injective (perm j.1 x) from h.2.1.comp j.1.injective) j.2
  rwa [sample_perm] at e

lemma task_move (j : Job n) (g : S ≃ᵐ S) (x : Fin n → S) :
    task j (g ∘ x) = (task j x).move g := kept_move _ _ _

omit [MeasurableSpace S] in
lemma task_eq (x : Fin n → S) (hx : Function.Injective x) {t : Rows n} {j : Job n}
    (e : selectedSet j = t.val) : task j x = kept t x := by
  apply kept_perm hx
  intro i
  rw [← e,mem_selected,Equiv.symm_apply_apply]

def Flexible (K : Kernel I n) (l : Fin n → I) : Prop := ∀ j, 0 < due K l j →
  ∃ i, F.Active l i ∧ i ∉ selectedSet j

def Forced (K : Kernel I n) (l : Fin n → I) : Prop :=
  ∃ t : Rows n, ∀ j, 0 < due K l j → selectedSet j = t.val

structure Distribution (K : Kernel I n) : Prop where
  nonneg : ∀ l s, 0 ≤ K l s
  total : ∀ l, ∑ s, K l s = 1

variable {F} {K : Kernel I n} {l : Fin n → I}

omit [Fintype I] in
lemma due_total (h : Distribution K) (l) : ∑ j, due K l j = Ordering.size n := by
  rw [Fintype.sum_prod_type]
  simp only [due,h.total,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,Ordering.size]

theorem chamber_choice [MeasurableEq S] (a : F.Arcs) (h : Distribution K)
    (d : Flexible F K l ∨ Forced K l) :
    ∃ g, ChamberChoice F l (Ordering.size n) (due K l) task g := by
  have m (j) : 0 ≤ due K l j := h.nonneg _ _
  rcases d with q|⟨t,q⟩
  · refine choose_blind a (size_pos _) m (due_total h _) task_meas (task_sub _ _)
      (fun j g _ => task_move j g) ?_
    intro j hj B
    obtain ⟨i,u,b⟩ := q j hj
    exact ⟨i,u,kept_blind j.2 j.1 B (mt (mem_selected j i).mpr b)⟩
  · exact ⟨_,choose_fixed m (due_total h _) (kept_meas t)
      (fun _ hx => kept_subset hx.2.1 _) (fun g _ => kept_move t g)
      (fun j hj x hx => task_eq _ hx.2.1 (q j hj))⟩

end EquivariantThinning.Tori.Late
