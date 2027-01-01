module

public import ChamberDispatch

@[expose] public section

/-!
# Reassembling probabilities on permutation-invariant classes of label lists
-/
open MeasureTheory Set Filter IIDCloud
open scoped Classical
noncomputable section
namespace EquivariantThinning.Tori.Late
open Cube EquivariantThinning.Ordering Repair

variable {I S : Type*} [Fintype I] [MeasurableSpace S] {n : ℕ}
variable (F : Family I S)

def portion (K : Kernel I n) (A : Set (Fin n → I)) (B : Set (Cloud S)) :=
  ∑ l, if l ∈ A then F.freq l * ∑ s, K l s * event F B l s else 0

variable {F} [StandardBorelSpace S] {K : Kernel I n} {A : Set (Fin n → I)} {B : Set (Cloud S)}
variable (a : F.Arcs)

include a in
lemma cell_expand (hB : MeasurableSet B) (l : Fin n → I) (s : Rows n) :
    F.freq l * event F B l s =
      ∑ π : P n, (iid F.law n).real (F.cell (perm π.symm l) ∩ task (π,s) ⁻¹' B) := by
  rw [event,← F.row_real l (hB.preimage (kept_meas _)),
    domain_integral a ((F.row_meas l).inter (hB.preimage (kept_meas _)))]
  apply Finset.sum_congr rfl
  intro π _
  apply congrArg
  ext x
  have e : F.labels (perm π x) = l ↔ F.labels x = perm π.symm l := by
    constructor
    · intro p
      exact funext fun i => by simpa [Family.labels,perm] using congrFun p (π.symm i)
    · intro p
      change perm π (F.labels x) = _
      rw [p,perm_perm,show π.symm * π = 1 from inv_mul_cancel π,perm_one]
  simp only [mem_inter_iff,mem_preimage,Family.row,mem_ofPred_eq,e,Family.cell,
    task,Function.comp_apply]
  tauto

include a in
lemma cell_sum (k : Kernel I n) (hA : Symmetric A) (hB : MeasurableSet B) :
    portion F k A B =
      ∑ l, if l ∈ A then ∑ j, due k l j * (iid F.law n).real (F.cell l ∩ task j ⁻¹' B)
        else 0 := by
  let W (π : P n) (s : Rows n) (l : Fin n → I) :=
    if l ∈ A then due k l (π,s) * (iid F.law n).real (F.cell l ∩ task (π,s) ⁻¹' B) else 0
  have one (l : Fin n → I) :
      (if l ∈ A then F.freq l * ∑ s, k l s * event F B l s else 0) =
      ∑ π : P n, ∑ s, W π s (perm π.symm l) := by
    by_cases h : l ∈ A
    · rw [ite_eq_left h,Finset.mul_sum,Finset.sum_comm (s := Finset.univ (α := P n))]
      apply Finset.sum_congr rfl
      intro s _
      rw [mul_left_comm,cell_expand a hB,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro π _
      unfold W
      rw [ite_eq_left ((hA _ _).mpr h),due]
      simp only [perm_perm,show π.symm * π = 1 from inv_mul_cancel π,perm_one]
    simp only [W,hA _ _,ite_eq_right h,Finset.sum_const_zero]
  have shifted (π : P n) : (∑ l : Fin n → I, ∑ s, W π s (perm π.symm l)) =
      ∑ l, ∑ s, W π s l := by
    exact (π.arrowCongr (Equiv.refl I)).sum_comp (fun l => ∑ s, W π s l)
  unfold portion
  simp only [one]
  rw [Finset.sum_comm]
  simp only [shifted]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  by_cases h : l ∈ A <;> simp only [W,h,ite_true,ite_false,Finset.sum_const_zero,
    Fintype.sum_prod_type]

include a in
theorem rollout_mass {f : (Fin n → I) → LabelRule S n}
    (r : ∀ l, ChamberChoice F l (Ordering.size n) (due K l) task (f l))
    (hA : Symmetric A) (hB : MeasurableSet B) (no : ∅ ∉ B) :
    (iid F.law n).real (F.labels ⁻¹' A ∩ rollout F f ⁻¹' B) = portion F K A B := by
  have u := rollout_rule a r
  have s (π : P n) (x : Fin n → S) :
      perm π x ∈ F.labels ⁻¹' A ∩ rollout F f ⁻¹' B ↔ x ∈ F.labels ⁻¹' A ∩ rollout F f ⁻¹' B :=
    and_congr (hA π (F.labels x)) (by rw [mem_preimage,u.labels,mem_preimage])
  rw [domain_constant a ((pattern_meas F A).inter (hB.preimage u.meas)) s,
    cover_rows (hB.preimage u.meas),Finset.mul_sum,cell_sum a K hA hB]
  apply Finset.sum_congr rfl
  intro l _
  by_cases h : l ∈ A
  · have e : F.cell l ∩ rollout F f ⁻¹' B = F.cell l ∩ f l ⁻¹' B := by
      ext x
      simp only [mem_inter_iff,mem_preimage]
      exact and_congr_right fun hx => by rw [rollout_on a hx]
    rw [ite_eq_left h,ite_eq_left h,e]
    exact (r l).law B hB no
  simp [h]

end EquivariantThinning.Tori.Late
