module

public import RowPayments
public import CircleBands

@[expose] public section

/-!
# Exact conditional law of projecting entire components and cutting a duplicate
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

open Large CircleRows Rounding Counts
variable [StandardBorelSpace S] {a b c : ℝ} {y z : I → ℕ}

def mask (y : I → ℕ) (X : I → Cloud S) (i : I) : Cloud S :=
  if y i = 0 then ∅ else X i

omit [Fintype I] [StandardBorelSpace S] in
lemma mask_meas (y : I → ℕ) : Measurable (mask (S := S) y) := by
  refine Measurable.of_eval fun i => ?_
  by_cases h : y i = 0
  · simp only [mask,h,ite_true]; exact measurable_const
  simp only [mask,h,ite_false]
  exact measurable_pi_apply _

omit [StandardBorelSpace S] in
lemma mask_rule (y : I → ℕ) : F.VectorRule (F.merge ∘ mask y) := by
  refine ⟨F.merge_meas.comp (mask_meas _),?_,?_⟩
  · intro C X h
    refine F.merge_sub fun i => ?_
    by_cases t : y i = 0
    · rw [mask,ite_eq_left t]
      exact empty_subset _
    rw [mask,ite_eq_right t]
    exact h _
  intro g h X
  have e : mask y (fun i => (X i).move g) = fun i => (mask y X i).move g := by
    funext i
    by_cases t : y i = 0 <;> simp [mask,t]
  rw [Function.comp_apply,e,F.merge_move h]
  rfl

lemma clear_law (i : I) (n : ℕ) :
    MeasurePreserving (fun _ => ∅) (F.positions i n) (F.positions i 0) := by
  refine ⟨measurable_const,?_⟩
  ext B h
  have e : sample (n := 0) (S := S) = fun _ => ∅ := funext sample_empty
  rw [Measure.map_apply measurable_const h,positions,positions,e,Measure.map_apply measurable_const h]
  by_cases q : (∅ : Cloud S) ∈ B
  · simp [q,Measure.map_apply measurable_sample]
  simp [q]

lemma mask_law (h : ∀ i, y i = 0 ∨ z i = y i) :
    MeasurePreserving (mask y) (F.conditional z) (F.conditional y) := by
  refine measurePreserving_pi (fun i => F.positions i (z i)) (fun i => F.positions i (y i))
    (f := fun i x => if y i = 0 then ∅ else x) (fun i => ?_)
  by_cases e : y i = 0
  · simpa only [e,ite_true] using F.clear_law i (z i)
  simp only [ite_eq_right e,(h i).resolve_left e]
  exact MeasurePreserving.id _

theorem payment_rule (o : F.LocalOrders) (hm : 2 ≤ Fintype.card I) (ha : 0 < a)
    (h : Large.Allowed a y z c) :
    ∃ K, F.VectorRule K ∧ ∀ B, MeasurableSet B → ∅ ∉ B →
      CircleRows.weight a z * (F.conditional z).real (K ⁻¹' B) =
        c * (F.conditional y).real (F.merge ⁻¹' B) := by
  rcases h with ⟨p,⟨rfl,q⟩|⟨u,i,t,rfl⟩⟩
  · refine ⟨_,F.mask_rule y,fun _ m _ => ?_⟩
    rw [preimage_comp,(F.mask_law q).measureReal_preimage (m.preimage F.merge_meas).nullMeasurableSet]
  obtain ⟨r⟩ := o.drop y i t
  obtain ⟨K,s,e⟩ := r.mix (weight_pos hm ha _) (p := fun _ : Unit => c)
    (fun _ => p) (by simpa using u) (K := fun _ => F.merge) (fun _ => F.merge_rule)
  exact ⟨K,s,fun B m k => by simpa using e B m k⟩

end Family
end Tori
end EquivariantThinning
