module

public import ReserveRatio

@[expose] public section

/-!
# An injective reservation by duplicating a label in the support
-/
open Set Function
open scoped Classical
noncomputable section
namespace EquivariantThinning.Tori.Rounding

variable {I X : Type*} [Fintype I] [Fintype X]

def support (z : I → ℕ) := Finset.univ.filter (fun i => 0 < z i)

def duplicate (z : I → ℕ) (i j : I) := z j + if j = i then 1 else 0

abbrev Many (I : Type*) [Fintype I] := {z : I → ℕ // 2 ≤ ∑ i, z i}

lemma support_nonempty (y : Many I) : (support y.val).Nonempty := by
  by_contra h
  have u : ∀ i, y.val i = 0 := by
    intro i
    exact Nat.eq_zero_of_not_pos fun p => h ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,p⟩⟩
  have k := y.property
  simp [u] at k

def chooseLabel (y : Many I) := (support_nonempty y).choose

lemma choose_pos (y : Many I) : 0 < y.val (chooseLabel y) :=
  (Finset.mem_filter.mp (support_nonempty y).choose_spec).2

def reserved (y : Many I) := duplicate y.val (chooseLabel y)

lemma repeated (y : Many I) : 2 ≤ reserved y (chooseLabel y) := by
  simp only [reserved,duplicate,ite_true]
  exact Nat.succ_le_succ (choose_pos y)

lemma preserved (y : Many I) : support (reserved y) = support y.val := by
  ext i
  simp only [support,Finset.mem_filter,Finset.mem_univ,true_and,reserved,duplicate]
  by_cases h : i = chooseLabel y
  · subst i
    simp [choose_pos y]
  · simp [h]

theorem reservation_injective : Injective (reserved (I := I)) := by
  intro y z e
  have k : support y.val = support z.val := by rw [← preserved y,← preserved z,e]
  have t : chooseLabel y = chooseLabel z := by
    have v : ∀ (A B : Finset I) (p : A.Nonempty) (q : B.Nonempty),
        A = B → p.choose = q.choose := by rintro A _ _ _ rfl; rfl
    exact v _ _ _ _ k
  apply Subtype.ext
  funext i
  have a := congrFun e i
  simp only [reserved,duplicate,t,add_left_inj] at a
  exact a

lemma sum_reserved (y : Many I) : ∑ i, reserved y i = (∑ i, y.val i) + 1 := by
  simp [reserved,duplicate,Finset.sum_add_distrib]

def denominator (z : I → ℕ) : ℝ := ∏ i, (z i).factorial

lemma denominator_pos (z : I → ℕ) : 0 < denominator z :=
  Finset.prod_pos fun i _ => Nat.cast_pos.mpr (Nat.factorial_pos (z i))

lemma denominator_reserved (y : Many I) :
    denominator (reserved y) =
      ((y.val (chooseLabel y) : ℝ)+1) * denominator y.val := by
  have e (i) : ((reserved y i).factorial : ℝ) =
      (if i = chooseLabel y then (y.val (chooseLabel y) : ℝ)+1 else 1) *
        (y.val i).factorial := by
    by_cases v : i = chooseLabel y
    · subst i
      simp [reserved,duplicate,Nat.factorial_succ]
    · simp [reserved,duplicate,v]
  simp only [denominator,e,Finset.prod_mul_distrib,Finset.prod_ite_eq',
    Finset.mem_univ,ite_true]

end EquivariantThinning.Tori.Rounding
