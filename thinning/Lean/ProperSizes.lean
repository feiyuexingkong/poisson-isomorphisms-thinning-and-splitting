module

public import RepairIdentity
public import OrderRows

@[expose] public section

/-!
# Uniform index selection at each prescribed proper size
-/
open Set Function
open scoped Classical
noncomputable section
namespace EquivariantThinning.Tori.Late.Repair

variable {I L : Type*} [Fintype I] [Fintype L] {c : L}

variable {n : ℕ}

abbrev Rows (n : ℕ) := Proper (Fin n)

lemma rows_card (n : ℕ) : Fintype.card (Rows n) = 2^n-1 := by
  unfold Rows Proper
  rw [Fintype.card_subtype_compl (fun s : Finset (Fin n) => s = Finset.univ),
    Fintype.card_finset,Fintype.card_fin]
  simp

def size (s : Rows n) : Fin n :=
  ⟨s.val.card,by
    have t := Finset.card_lt_card
      (show s.val ⊂ Finset.univ from ⟨Finset.subset_univ _,fun h =>
        s.property (Finset.Subset.antisymm (Finset.subset_univ _) h)⟩)
    simpa using t⟩

lemma fiber_size (i : Fin n) : Fintype.card {s : Rows n // size s = i} = n.choose i.val := by
  let iso : {s : Rows n // size s = i} ≃ {s : Finset (Fin n) // s.card = i.val} := {
    toFun := fun s => ⟨s.val.val,congrArg Fin.val s.property⟩
    invFun := fun s =>
      ⟨⟨s.val,by
        intro h
        have z := s.property
        rw [h,Finset.card_univ,Fintype.card_fin] at z
        exact i.isLt.ne z.symm⟩,Fin.ext s.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  rw [Fintype.card_congr iso,Fintype.card_finset_len,Fintype.card_fin]

def uniform (v : Fin n → ℝ) (s : Rows n) := v (size s) / (n.choose (size s).val : ℝ)

lemma uniform_sum (v g : Fin n → ℝ) :
    ∑ s, uniform v s * g (size s) = ∑ i, v i * g i := by
  rw [← Fintype.sum_fiberwise size]
  apply Finset.sum_congr rfl
  intro i _
  have q : 0 < (n.choose i.val : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos i.isLt.le)
  have e (s : {s : Rows n // size s = i}) : size s.val = i := s.property
  simp only [uniform,e,Finset.sum_const,Finset.card_univ,fiber_size,
    nsmul_eq_mul,← mul_assoc,mul_div_cancel₀ _ q.ne']

lemma uniform_total {v : Fin n → ℝ} (h : ∑ i, v i = 1) :
    ∑ s, uniform v s = 1 := by simpa [h] using uniform_sum v (fun _ => 1)

lemma uniform_max (v : Fin n → ℝ) (hn : 0 < n) :
    ∃ s : Rows n, ∀ r, uniform v r ≤ uniform v s := by
  have e : Nonempty (Rows n) :=
    ⟨⟨∅,by intro h; have := congrArg Finset.card h; simp [hn.ne] at this⟩⟩
  exact Finite.exists_max (uniform v)

theorem uniform_enough {v : Fin n → ℝ} (h : ∑ i, v i = 1)
    {z : ℝ} (p : 0 < z) (q : (1-z)*2^n ≤ 1) {s : Rows n}
    (u : ∀ r, uniform v r ≤ uniform v s) :
    (1-z)/z ≤ uniform v s := by
  have t : (1:ℝ) ≤ (Fintype.card (Rows n):ℝ) * uniform v s := by
    simpa only [uniform_total h,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) fun r _ => u r
  have k : 0 < Fintype.card (Rows n) := Fintype.card_pos_iff.mpr ⟨s⟩
  have l : (Fintype.card (Rows n) : ℝ) = 2^n - 1 := by
    rw [rows_card,Nat.cast_sub (show 1 ≤ 2^n from Nat.one_le_two_pow)]
    norm_num
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr k : 0 < (Fintype.card (Rows n) : ℝ))
  refine le_trans ?_ t
  rw [l,← mul_div_assoc,div_le_one p]
  linarith only [q]

end EquivariantThinning.Tori.Late.Repair
