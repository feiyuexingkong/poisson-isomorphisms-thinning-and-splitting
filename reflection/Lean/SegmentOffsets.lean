module

public import SegmentRecords
public import Mathlib.Order.Int.LeastGreatest

@[expose] public section

/-! # Every gap belongs to the extracted record at its actual position -/
open MeasureTheory Set Filter Function
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry.Segment

variable {E : Type*}


def accumulated (s : ℕ → Piece E) (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, ((s i).1 + 2)

def offset (y : ℤ → Piece E) : ℤ → ℤ
  | .ofNat n => accumulated (halves y).2 n
  | .negSucc n => -(accumulated (halves y).1 (n+1) : ℤ)

lemma acc_step (s : ℕ → Piece E) (n : ℕ) :
    accumulated s (n+1) = accumulated s n + ((s n).1+2) := Finset.sum_range_succ _ n

lemma acc_ge (s : ℕ → Piece E) (n : ℕ) : n ≤ accumulated s n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => rw [acc_step];omega

@[simp]
lemma offset_zero (y : ℤ → Piece E) : offset y 0 = 0 := by
  change (accumulated _ 0 : ℤ) = 0
  simp [accumulated]

lemma offset_step (y : ℤ → Piece E) (i : ℤ) :
    offset y (i+1) = offset y i + ((y i).1:ℤ) + 2 := by
  cases i with
  | ofNat n =>
    change (accumulated (halves y).2 (n+1) : ℤ) =
      accumulated (halves y).2 n + (((halves y).2 n).1:ℤ) + 2
    rw [acc_step]
    omega
  | negSucc n =>
    have e : offset y (.negSucc n + 1) = -(accumulated (halves y).1 n : ℤ) := by
      cases n
      · change offset y 0 = _
        simp [accumulated]
      rfl
    rw [e]
    change _ = -(accumulated (halves y).1 (n+1) : ℤ) + (((halves y).1 n).1:ℤ) + 2
    rw [acc_step]
    omega

lemma offset_mono (y : ℤ → Piece E) : StrictMono (offset y) := by
  apply strictMono_int_of_lt_succ
  intro i
  rw [offset_step]
  omega

lemma cover (y : ℤ → Piece E) (z : ℤ) : ∃ i : ℤ, offset y i ≤ z ∧ z < offset y (i+1) := by
  have b : ∃ p : ℤ, ∀ k : ℤ, offset y k ≤ z → k ≤ p := by
    refine ⟨max z 0,?_⟩
    rintro (n|n) h
    · change (accumulated (halves y).2 n : ℤ) ≤ z at h
      change (n:ℤ) ≤ max z 0
      have := acc_ge (halves y).2 n
      omega
    omega
  have a : ∃ i : ℤ, offset y i ≤ z := by
    refine ⟨.negSucc z.natAbs,?_⟩
    change -(accumulated (halves y).1 (z.natAbs+1) : ℤ) ≤ z
    have := acc_ge (halves y).1 (z.natAbs+1)
    omega
  obtain ⟨i,hi,hj⟩ := Int.exists_greatest_of_bdd (P := fun k => offset y k ≤ z) b a
  exact ⟨i,hi,lt_of_not_ge fun e => by have := hj _ e;omega⟩

lemma iterate_remain (L R : Set E) (x : ℕ → E) (n j : ℕ) :
    (remain L R)^[n] x j = x (accumulated (pieces L R x) n + j) := by
  induction n generalizing j with
  | zero => simp [accumulated]
  | succ n ih =>
    rw [iterate_succ_apply',remain,drop,ih,acc_step,← Nat.add_assoc]
    rfl

lemma read_piece (L R : Set E) (x : ℕ → E) (n : ℕ) (i : Fin ((pieces L R x n).1+2)) :
    (pieces L R x n).2 i = x (accumulated (pieces L R x) n + i.val) :=
  iterate_remain L R x n i.val

lemma pointwise (L R : Set E) (x : ℤ → E) (i : ℤ)
    (j : Fin ((records L R x i).1 + 2)) :
    (records L R x i).2 j = x (offset (records L R x) i + (j.val:ℤ)) := by
  cases i with
  | ofNat n =>
    let s := pieces L R (halves x).2
    change (s n).2 j = x ((accumulated s n : ℤ) + (j.val:ℤ))
    rw [← Int.natCast_add]
    exact read_piece L R (halves x).2 n j
  | negSucc n =>
    let s := pieces R L (halves x).1
    let t := leftBlocks L R (halves x).1
    have e : accumulated t (n+1) = accumulated s n + ((s n).1 + 2) := by
      rw [acc_step];rfl
    change (s n).2 j.rev = x (-(accumulated t (n+1) : ℤ) + (j.val:ℤ))
    have q : Int.negSucc (accumulated s n + j.rev.val) =
        -(accumulated t (n+1) : ℤ) + (j.val:ℤ) := by
      rw [e,Fin.val_rev]
      have ej : (records L R x (Int.negSucc n)).1 = (s n).1 := rfl
      have hj : j.val < (s n).1 + 2 := j.isLt
      omega
    rw [← q]
    exact read_piece R L (halves x).1 n j.rev

end RenewalSymmetry.Segment
