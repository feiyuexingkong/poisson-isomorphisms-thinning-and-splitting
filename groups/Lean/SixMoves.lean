module

public import CountTable

@[expose] public section

/-!
# Finite six-cell moves at any cutoff

Use one copy of the permutation of three cells for every source (i,j)
with j positive and i+j at most m. The row, column and antidiagonal
totals are preserved separately for every source.
-/

open Real FinitePoissonSplitting
noncomputable section
namespace PoissonGroups

def atom (i j x y : ℕ) : ℝ := if x = i ∧ y = j then 1 else 0

lemma atom_row (i j x : ℕ) : HasSum (atom i j x) (if x = i then 1 else 0) := by
  simpa [atom] using (hasSum_single (f := atom i j x) j (by
    intro b h
    simp [atom,h]))

lemma atom_col (i j y : ℕ) :
    HasSum (fun x => atom i j x y) (if y = j then 1 else 0) := by
  simpa [atom] using (hasSum_single (f := fun x => atom i j x y) i (by
    intro b h
    simp [atom,h]))

lemma atom_diag (i j n : ℕ) : diag (atom i j) n = if i+j = n then 1 else 0 := by
  unfold diag
  by_cases he : i+j=n
  · subst n
    rw [ite_eq_left rfl,Finset.sum_eq_single i]
    · simp [atom]
    · intro x _ h
      simp [atom,h]
    · intro h
      simp only [Finset.mem_range] at h
      omega
  rw [ite_eq_right he]
  apply Finset.sum_eq_zero
  intro x hx
  have := Finset.mem_range.mp hx
  exact ite_eq_right (by omega)

def changeSix (h i j : ℕ) : Table := fun x y =>
  atom (i+j) 0 x y + atom i h x y + atom (i+h) j x y -
    (atom i j x y + atom (i+j) h x y + atom (i+h) 0 x y)

lemma changeSix_row (h i j x : ℕ) : HasSum (changeSix h i j x) 0 := by
  have p := (((atom_row (i+j) 0 x).add (atom_row i h x)).add
    (atom_row (i+h) j x)).sub (((atom_row i j x).add (atom_row (i+j) h x)).add
      (atom_row (i+h) 0 x))
  convert p using 1
  · rfl
  · ring

lemma changeSix_col (h i j y : ℕ) :
    HasSum (fun x => changeSix h i j x y) 0 := by
  have p := (((atom_col (i+j) 0 y).add (atom_col i h y)).add
    (atom_col (i+h) j y)).sub (((atom_col i j y).add (atom_col (i+j) h y)).add
      (atom_col (i+h) 0 y))
  convert p using 1
  · rfl
  · ring

lemma changeSix_diag (h i j n : ℕ) : diag (changeSix h i j) n = 0 := by
  simp only [changeSix,diag,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  have q := atom_diag
  unfold diag at q
  simp only [q,add_zero,show i+h+j = i+j+h by omega]
  ring

def wt (a b : ℝ) (m i j : ℕ) : ℝ :=
  if 0 < j ∧ i+j ≤ m then expTerm a i * expTerm b j else 0

def smallChange (a b : ℝ) (m : ℕ) : Table := fun x y =>
  ∑ i ∈ Finset.range (m+1), ∑ j ∈ Finset.range (m+1),
    wt a b m i j * changeSix (m+1) i j x y

lemma smallChange_row (a b : ℝ) (m x : ℕ) : HasSum (smallChange a b m x) 0 := by
  have e := hasSum_sum (s := Finset.range (m+1)) fun i _ =>
      hasSum_sum (s := Finset.range (m+1)) fun j _ =>
        (changeSix_row (m+1) i j x).mul_left (wt a b m i j)
  simp only [mul_zero,Finset.sum_const_zero] at e
  exact e

lemma smallChange_col (a b : ℝ) (m y : ℕ) :
    HasSum (fun x => smallChange a b m x y) 0 := by
  have e := hasSum_sum (s := Finset.range (m+1)) fun i _ =>
      hasSum_sum (s := Finset.range (m+1)) fun j _ =>
        (changeSix_col (m+1) i j y).mul_left (wt a b m i j)
  simp only [mul_zero,Finset.sum_const_zero] at e
  exact e

lemma smallChange_diag (a b : ℝ) (m n : ℕ) : diag (smallChange a b m) n = 0 := by
  unfold smallChange diag
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  rw [← Finset.mul_sum]
  exact mul_eq_zero_of_right _ (changeSix_diag _ _ _ _)

end PoissonGroups
