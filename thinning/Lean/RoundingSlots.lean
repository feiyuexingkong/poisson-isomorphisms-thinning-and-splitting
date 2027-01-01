module

public import FractionalHall

@[expose] public section

/-!
# Equal loads rounded with a single optional slot per recipient
-/
open Set Function
open scoped Classical
noncomputable section
namespace EquivariantThinning.Tori.Rounding

variable {I X : Type*} [Fintype I] [Fintype X]

variable {p : X → I → ℝ} {u : ℝ} {k d : ℕ}

def coeff (u : ℝ) (k : ℕ) : Option (Fin k) → ℝ
  | none => 1 - k / u
  | some _ => 1 / u

def pad (m k : ℕ) : Option (Fin k) → ℝ
  | none => 1 / m
  | some _ => 0

def place (p : X → I → ℝ) (u : ℝ) (k d : ℕ) :
    X ⊕ Fin d → I × Option (Fin k) → ℝ
  | .inl x, (i,t) => p x i * coeff u k t
  | .inr _, (_,t) => pad (Fintype.card I) k t

omit [Fintype X] in
lemma place_nonneg (pos : ∀ x i, 0 ≤ p x i) (hu : 0 < u) (h : k ≤ u)
    (x : X ⊕ Fin d) (i : I × Option (Fin k)) : 0 ≤ place p u k d x i := by
  rcases i with ⟨i,t⟩
  rcases x with x|x
  · refine mul_nonneg (pos _ _) ?_
    cases t
    · exact sub_nonneg.mpr ((div_le_one hu).mpr h)
    · exact div_nonneg zero_le_one hu.le
  · cases t
    · exact div_nonneg zero_le_one (Nat.cast_nonneg _)
    · exact le_rfl

omit [Fintype X] in
lemma place_row (rows : ∀ x, ∑ i, p x i = 1) (hm : (0:ℝ) < Fintype.card I)
    (x : X ⊕ Fin d) : ∑ i, place p u k d x i = 1 := by
  rw [Fintype.sum_prod_type]
  rcases x with x|x
  · have z : (∑ t, coeff u k t) = 1 := by
      rw [Fintype.sum_option]
      simp only [coeff,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      ring
    simp only [place,← Finset.mul_sum,z,mul_one,rows]
  · simp only [place,Fintype.sum_option,pad,Finset.sum_const_zero,add_zero,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul,mul_div_cancel₀ _ hm.ne']

lemma place_col (cols : ∀ i, ∑ x, p x i = u)
    (hm : (0:ℝ) < Fintype.card I) (hu : 0 < u)
    (eq : (d:ℝ) = Fintype.card I * (k + 1 - u : ℝ))
    (i : I × Option (Fin k)) : (∑ x, place p u k d x i) = 1 := by
  rcases i with ⟨i,t⟩
  simp only [Fintype.sum_sum_type,place,← Finset.sum_mul,cols,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  cases t <;> simp only [coeff,pad,eq] <;> field_simp <;> ring

end EquivariantThinning.Tori.Rounding
