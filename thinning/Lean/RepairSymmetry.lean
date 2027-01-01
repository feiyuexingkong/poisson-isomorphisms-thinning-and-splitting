module

public import ProperSizes

@[expose] public section

/-!
# Covariance of the repair under every label permutation fixing the distinguished label
-/
open Set Function
open scoped Classical
noncomputable section
namespace EquivariantThinning.Tori.Late.Repair

variable {I L : Type*} [Fintype I] [Fintype L] {c : L}

variable {w : L → ℝ} {p : Proper I → ℝ} {D : Plain I c → Proper I}
variable (e : L ≃ L) (ec : e c = c)
include ec

omit [Fintype L] [Fintype I] in
lemma ne_center {i : L} (h : i ≠ c) : e i ≠ c := e.injective.ne h ∘ (·.trans ec.symm)

def rename : Plain I c ≃ Plain I c where
  toFun := fun x => ⟨e ∘ x.val,fun i => ne_center e ec (x.property i)⟩
  invFun := fun x => ⟨e.symm ∘ x.val,fun i =>
    ne_center e.symm (show e.symm c = c from e.symm_apply_eq.mpr ec.symm) (x.property i)⟩
  left_inv := fun _ => Subtype.ext (funext fun _ => e.symm_apply_apply _)
  right_inv := fun _ => Subtype.ext (funext fun _ => e.apply_symm_apply _)

omit [Fintype L] [Fintype I] in
lemma rename_fresh (x : Plain I c) (i : I) :
    fresh (rename e ec x) i = e ∘ fresh x i := by
  funext j
  by_cases t : j = i
  · subst j
    rw [fresh_at,Function.comp_apply,fresh_at,ec]
  rw [fresh_other _ t,Function.comp_apply,fresh_other _ t]
  rfl

omit ec [Fintype I] [Fintype L] in
lemma unit_rename (x y : I → L) : unitAt (e ∘ x) (e ∘ y) = unitAt x y := by
  have q : e ∘ y = e ∘ x ↔ y = x :=
    ⟨fun t => funext fun i => e.injective (congrFun t i),fun t => by rw [t]⟩
  simp only [unitAt,q]

omit [Fintype L] in
lemma adjust_rename (x : Plain I c) (y : I → L) (s r b : Proper I) :
    adjust (rename e ec x) s r (e ∘ y) b = adjust x s r y b := by
  simp only [adjust,exchange,rename_fresh,unit_rename,
    show (rename e ec x).val = e ∘ x.val from rfl]

theorem repaired_rename (hw : ∀ i, w (e i) = w i) (hd : ∀ x, D (rename e ec x) = D x)
    (p : Proper I → ℝ) (y : I → L) (b : Proper I) :
    repaired w p D (e ∘ y) b = repaired w p D y b := by
  have t (u : I → L) : mass w (e ∘ u) = mass w u := by simp [mass,hw]
  unfold repaired table
  rw [t]
  congr 2
  symm
  apply Fintype.sum_equiv (rename e ec)
  intro x
  rw [show (rename e ec x).val = e ∘ x.val from rfl,t,hd]
  simp only [adjust_rename e ec]

omit ec in
lemma all_center [Nontrivial I] (w : L → ℝ) (p : Proper I → ℝ) (D : Plain I c → Proper I)
    (h : ∀ i, 0 < w i) (b : Proper I) :
    repaired w p D (fun _ => c) b = p b := by
  obtain ⟨i⟩ := (inferInstance : Nonempty I)
  obtain ⟨j,n⟩ := exists_ne i
  have q : parents c (fun _ : I => c) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x t
    have z := parent_at (y := fun _ => c) (i := i) rfl t
    exact n ((fresh_iff x i j).mp (by rw [← z]))
  have v : 0 < mass w (fun _ : I => c) := Finset.prod_pos fun _ _ => h _
  rw [repaired,table_other w p D (i := i) rfl,q,Finset.sum_empty,add_zero,
    mul_div_cancel_left₀ _ v.ne']

end EquivariantThinning.Tori.Late.Repair
