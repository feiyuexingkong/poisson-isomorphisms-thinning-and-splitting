module

public import SegmentValid
public import PalmCoordinates

@[expose] public section

/-! # Physical positions and re-rooting commute with concatenation -/
open MeasureTheory Set Filter Function
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry.Segment

variable {E : Type*}


open RenewalSymmetry.Palm.Line

lemma offset_pred (y : Series (Piece E)) (i : ℤ) :
    offset y (i-1) = offset y i - ((y (i-1)).1:ℤ) - 2 := by
  have e := offset_step y (i-1)
  rw [sub_add_cancel] at e
  omega

lemma offset_roll (y : Series (Piece E)) (n i : ℤ) :
    offset (roll n y) i = offset y (n+i) - offset y n := by
  induction i using Int.inductionOn' (b := 0) with
  | zero => simp
  | succ i _ ih =>
    rw [offset_step,ih,← add_assoc,offset_step]
    simp only [roll]
    omega
  | pred i _ ih =>
    rw [offset_pred,ih,← add_sub_assoc,offset_pred]
    simp only [roll,← add_sub_assoc]
    omega

theorem stitch_roll (y : Series (Piece E)) (n : ℤ) :
    stitch (roll n y) = roll (offset y n) (stitch y) := by
  funext z
  obtain ⟨i,l,r⟩ := cover (roll n y) z
  rw [offset_step] at r
  let j : Fin (((roll n y) i).1+2) := ⟨(z-offset (roll n y) i).toNat,by omega⟩
  have e : offset (roll n y) i + (j.val:ℤ) = z := by simp only [j];omega
  rw [← e,stitch_point]
  change (y (n+i)).2 j = stitch y (offset y n + (offset (roll n y) i + (j.val:ℤ)))
  rw [offset_roll,show offset y n + (offset y (n+i) - offset y n + (j.val:ℤ)) =
    offset y (n+i) + (j.val:ℤ) by omega]
  exact (stitch_point y (n+i) j).symm

theorem pos_interval (len : E → ℝ) (x : Series E) (z : ℤ) (k : ℕ) :
    pos len x (z+(k:ℤ)) = pos len x z + ∑ j ∈ Finset.range k, len (x (z+(j:ℤ))) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.cast_succ,← add_assoc,pos_succ,ih,Finset.sum_range_succ,add_assoc]

theorem pos_block (len : E → ℝ) (y : Series (Piece E)) (i : ℤ) :
    pos len (stitch y) (offset y (i+1)) = pos len (stitch y) (offset y i) + duration len (y i) := by
  rw [show offset y (i+1) = offset y i + (((y i).1+2:ℕ):ℤ) by rw [offset_step];omega,
    pos_interval,← Fin.sum_univ_eq_sum_range]
  congr 1
  unfold duration
  exact Finset.sum_congr rfl fun j _ => congrArg len (stitch_point y i j)

theorem stitch_pos (len : E → ℝ) (y : Series (Piece E)) (i : ℤ) :
    pos len (stitch y) (offset y i) = pos (duration len) y i := by
  induction i using Int.inductionOn' (b := 0) with
  | zero => simp
  | succ i _ ih => rw [pos_block,ih,pos_succ]
  | pred i _ ih =>
    have e := pos_block len y (i-1)
    rw [sub_add_cancel,ih] at e
    rw [pos_pred]
    exact eq_sub_iff_add_eq.mpr e.symm

theorem records_pos (len : E → ℝ) (L R : Set E) (x : Series E) (i : ℤ) :
    pos len x (offset (records L R x) i) = pos (duration len) (records L R x) i := by
  simpa only [stitch_records] using stitch_pos len (records L R x) i

theorem records_roll {L R : Set E} (d : Disjoint L R) {x : Series E}
    (h : ∀ i, records L R x i ∈ admissible L R) (n : ℤ) :
    records L R (roll (offset (records L R x) n) x) = roll n (records L R x) := by
  have q := records_stitch_of_good (roll n (records L R x)) (fun i => h (n+i)) d
  rwa [stitch_roll,stitch_records] at q

theorem stitch_reflection {L R : Set E} {φ : E → E} (d : Disjoint L R)
    (a : φ ⁻¹' L = R) (b : φ ⁻¹' R = L)
    (y : Series (Piece E)) (g : ∀ i, y i ∈ admissible L R) :
    stitch (mirror (reflected φ) y) = mirror φ (stitch y) := by
  have e := records_reflection a b (stitch y)
  rw [records_stitch_of_good y g d] at e
  rw [← e,stitch_records]

end RenewalSymmetry.Segment
