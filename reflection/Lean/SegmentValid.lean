module

public import SegmentInverse

@[expose] public section

/-! # Deterministic reconstruction on every sequence of legal segments -/
open MeasureTheory Set Filter Function
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry.Segment

variable {E : Type*}


variable {L R : Set E}

/-- A one-sided concatenation, expressed by all its original coordinates. -/
def Follows (x : ℕ → E) (s : ℕ → Piece E) :=
  ∀ n (j : Fin ((s n).1+2)), x (accumulated s n + j.val) = (s n).2 j

lemma event_at {x : ℕ → E} {s : ℕ → Piece E} (h : Follows x s)
    (g : ∀ i, s i ∈ admissible L R) (n : ℕ) :
    drop (accumulated s n) x ∈ event L R (s n).1 := by
  have e : front ((s n).1+2) (drop (accumulated s n) x) = (s n).2 := funext (h n)
  refine ⟨?_,?_⟩
  · exact Set.mem_preimage.mpr (e.symm ▸ (show (s n).2 ∈ good L R (s n).1 from g n))
  change x (accumulated s n + ((s n).1+2+0)) ∈ L
  rw [Nat.add_zero,← acc_step s n]
  have f := h (n+1) 0
  rw [Fin.val_zero,add_zero] at f
  rw [f]
  exact (g (n+1)).1

theorem unilateral {x : ℕ → E} {s : ℕ → Piece E} (h : Follows x s)
    (g : ∀ i, s i ∈ admissible L R) (d : Disjoint L R) :
    pieces L R x = s := by
  have e (n : ℕ) : cut L R (drop (accumulated s n) x) = (s n).1 :=
    ((event_iff d).mp (event_at h g n)).2.2
  have t (n : ℕ) : (remain L R)^[n] x = drop (accumulated s n) x := by
    induction n with
    | zero =>
      ext i
      simp [accumulated,drop]
    | succ n ih =>
      rw [iterate_succ_apply',ih,remain,e n,acc_step]
      ext i
      simp only [drop,Nat.add_assoc]
  funext n
  have p : front ((s n).1+2) (drop (accumulated s n) x) = (s n).2 := funext (h n)
  rw [pieces,t,take,e,p]

lemma follow_right (y : ℤ → Piece E) : Follows (halves (stitch y)).2 (halves y).2 := by
  intro n j
  change stitch y ((↑(accumulated (halves y).2 n + j.val)):ℤ) = _
  rw [Int.natCast_add]
  exact stitch_point y (.ofNat n) j

lemma follow_left (y : ℤ → Piece E) :
    Follows (halves (stitch y)).1 (fun i => backward ((halves y).1 i)) := by
  intro n j
  let i := Int.negSucc n
  have hj : j.val < (y i).1+2 := j.isLt
  have h : Int.negSucc (accumulated (halves y).1 n + j.val) =
      offset y i + (j.rev.val:ℤ) := by
    change _ = -(accumulated (halves y).1 (n+1) : ℤ) + (j.rev.val:ℤ)
    rw [acc_step,Fin.val_rev]
    change _ = -((accumulated (halves y).1 n + (((halves y).1 n).1+2) : ℕ) : ℤ) +
      (((((halves y).1 n).1+2 - (j.val+1)):ℕ):ℤ)
    change j.val < ((halves y).1 n).1 + 2 at hj
    omega
  change stitch y (.negSucc (accumulated (halves y).1 n + j.val)) = (y i).2 j.rev
  rw [h]
  exact stitch_point y i j.rev

theorem records_stitch_of_good (y : ℤ → Piece E) (g : ∀ i, y i ∈ admissible L R)
    (d : Disjoint L R) : records L R (stitch y) = y := by
  have hr := unilateral (follow_right y) (fun i => g (.ofNat i)) d
  have hl := unilateral (follow_left y)
    (fun i => good_turn _ (show (y (.negSucc i)).2 ∈ good L R _ from g _)) d.symm
  funext i
  cases i with
  | ofNat n => exact congrFun hr n
  | negSucc n =>
    change backward (pieces R L (halves (stitch y)).1 n) = y (.negSucc n)
    rw [hl]
    exact backward_twice _

end RenewalSymmetry.Segment
