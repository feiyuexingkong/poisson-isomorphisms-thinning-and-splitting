module

public import LargeRatios

@[expose] public section

/-!
# The input obtained by adding two previously absent labels
-/
open MeasureTheory Set Filter IIDCloud
open scoped Classical
noncomputable section
namespace EquivariantThinning.Tori.Large
open TV Counts CircleRows Bands Rounding

variable {I : Type*} [Fintype I] {a b : ℝ} {m n r j k d t : ℕ}

variable {y z : I → ℕ} {A C : Finset I}

lemma max_entry (y : I → ℕ) (i : I) : y i ≤ length y :=
  Finset.single_le_sum (f := y) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

lemma card_support (y : I → ℕ) : (support y).card ≤ length y := by
  rw [← rowOf_len]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [rowOf,support_iff]
  split <;> omega

lemma support_positive (h : 0 < length y) : (support y).Nonempty := by
  by_contra x
  have e (i) : y i = 0 := Nat.eq_zero_of_not_pos fun p => x ⟨i,(support_iff _ _).mpr p⟩
  simp [e,length] at h

lemma duplicate_length (y : I → ℕ) (i : I) :
    length (duplicate y i) = length y + 1 := by
  simp [length,duplicate,Finset.sum_add_distrib]

lemma duplicate_support {i : I} (h : 0 < y i) : support (duplicate y i) = support y := by
  ext j
  by_cases e : j = i <;> simp [support_iff,duplicate,e,h]

lemma duplicate_weight (a : ℝ) (y : I → ℕ) (i : I) :
    CircleRows.weight a (duplicate y i) =
      orbit (Fintype.card I) a (length y+1) / ((y i + 1:ℝ) * denominator y) := by
  have e (j) : ((duplicate y i j).factorial : ℝ) =
      (if j = i then (y i : ℝ)+1 else 1) * (y j).factorial := by
    by_cases v : j = i
    · subst j
      simp [duplicate,Nat.factorial_succ]
    · simp [duplicate,v]
  simp only [CircleRows.weight,duplicate_length,denominator,e,Finset.prod_mul_distrib,Finset.prod_ite_eq',
    Finset.mem_univ,ite_true]

def extend (y : I → ℕ) (C : Finset I) := y + rowOf (C \ support y)

lemma extend_has (y : I → ℕ) (C : Finset I) (i : I) (t : i ∈ support y) :
    extend y C i = y i := by simp [extend,rowOf,t]

lemma extend_new (y : I → ℕ) (C : Finset I) (i : I) (u : i ∈ C) (t : i ∉ support y) :
    extend y C i = 1 := by
  have e : y i = 0 := Nat.eq_zero_of_not_pos (mt (support_iff y i).mpr t)
  simp [extend,rowOf,u,t,e]

lemma extend_support (e : support y ⊆ C) : support (extend y C) = C := by
  ext i
  by_cases q : i ∈ support y
  · rw [support_iff,extend_has _ _ _ q]
    exact iff_of_true ((support_iff _ _).mp q) (e q)
  have v : y i = 0 := Nat.eq_zero_of_not_pos (mt (support_iff y i).mpr q)
  by_cases t : i ∈ C <;> simp [extend,rowOf,t,v,support]

lemma extend_projects (y : I → ℕ) (C : Finset I) (i : I) : y i = 0 ∨ extend y C i = y i :=
  (Nat.eq_zero_or_pos _).imp_right (fun p => extend_has _ _ _ ((support_iff _ _).mpr p))

lemma extend_denom (y : I → ℕ) (C : Finset I) : denominator (extend y C) = denominator y := by
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases q : i ∈ support y
  · rw [extend_has _ _ _ q]
  have v : y i = 0 := Nat.eq_zero_of_not_pos (mt (support_iff y i).mpr q)
  by_cases t : i ∈ C <;> simp [extend,rowOf,q,t,v]

lemma extend_len (e : support y ⊆ C) (h : C.card = (support y).card + 2) :
    length (extend y C) = length y + 2 := by
  rw [extend,length,Pi.add_def,Finset.sum_add_distrib]
  change length y + length (rowOf (C \ support y)) = _
  rw [rowOf_len,Finset.card_sdiff_of_subset e,h,Nat.add_sub_cancel_left]

end EquivariantThinning.Tori.Large
