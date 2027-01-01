module

public import PalmParsing

@[expose] public section

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry.Palm


namespace Line

open RenewalSymmetry.Segment (Piece stitch offset duration reflected offset_mono offset_zero
  offset_step offset_pred stitch_point stitch_pos stitch_roll offset_roll cover duration_meas
  duration_reflected stitch_meas)

variable {A : Type*} {len : A → ℝ} {E : Set (Series A)} {τ : A → A}
  {y : Series (Piece A)} {p : State (Piece A)}

def Legal (len : A → ℝ) (E : Set (Series A)) (y : Series (Piece A)) : Prop :=
  Good len (stitch y) ∧ ExactCuts E y

def Admitted (len : A → ℝ) (E : Set (Series A)) : Set (State (Piece A)) :=
  {p | Legal len E p.1 ∧ p.2 ∈ Ico 0 (roof (duration len) p.1)}

def expand (len : A → ℝ) (p : State (Piece A)) : State A := center len (stitch p.1,p.2)

lemma Legal.good (h : Legal len E y) : Good (duration len) y := by
  have m : StrictMono (pos (duration len) y) := by
    intro i j hij
    rw [← stitch_pos,← stitch_pos]
    exact h.1.mono (offset_mono y hij)
  refine ⟨fun i => ?_,fun r => ?_,fun r => ?_⟩
  · have t := m (show i < i+1 by omega)
    rwa [pos_succ,lt_add_iff_pos_right] at t
  · obtain ⟨k,hk⟩ := h.1.2.1 r
    obtain ⟨i,_,hi⟩ := cover y k
    exact ⟨i+1,by rw [← stitch_pos];exact hk.trans (h.1.mono hi)⟩
  · obtain ⟨k,hk⟩ := h.1.2.2 r
    obtain ⟨i,hi,_⟩ := cover y k
    exact ⟨i,by rw [← stitch_pos];exact (h.1.mono.monotone hi).trans_lt hk⟩

lemma admitted_valid (h : p ∈ Admitted len E) : Valid (duration len) p := ⟨h.1.good,h.2⟩

lemma expand_valid (h : p ∈ Admitted len E) : Valid len (expand len p) :=
  center_valid (p := (stitch p.1,p.2)) h.1.1

lemma ExactCuts.roll (h : ExactCuts E y) (n : ℤ) : ExactCuts E (Line.roll n y) := by
  intro j
  rw [stitch_roll,roll_add,h]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨k-n,by rw [offset_roll,add_sub_cancel];omega⟩
  · rintro ⟨k,hk⟩
    rw [offset_roll] at hk
    exact ⟨n+k,by omega⟩

lemma Legal.roll (h : Legal len E y) (n : ℤ) : Legal len E (Line.roll n y) :=
  ⟨by rw [stitch_roll]; exact h.1.roll _,h.2.roll n⟩

lemma offset_rev (τ : A → A) (y : Series (Piece A)) (i : ℤ) :
    offset (rev (reflected τ) y) i = -offset y (-i) := by
  induction i using Int.inductionOn' (b := 0) with
  | zero => simp
  | succ i _ ih =>
    rw [offset_step,ih,show -(i+1) = -i-1 by omega,offset_pred]
    change -offset y (-i) + ((y (-i-1)).1:ℤ) + 2 = _
    omega
  | pred i _ ih =>
    rw [offset_pred,ih,show -(i-1) = -i+1 by omega,offset_step]
    have hi : ((rev (reflected τ) y) (i-1)).1 = (y (-i)).1 := by
      change (y (-(i-1)-1)).1 = _
      rw [show -(i-1)-1 = -i by omega]
    rw [hi]
    omega

theorem stitch_rev (τ : A → A) (y : Series (Piece A)) :
    stitch (rev (reflected τ) y) = rev τ (stitch y) := by
  funext k
  let z := rev (reflected τ) y
  obtain ⟨i,hl,hr⟩ := cover z k
  rw [offset_step] at hr
  let j : Fin ((z i).1+2) := ⟨(k-offset z i).toNat,by omega⟩
  have ej : offset z i + (j.val:ℤ) = k := by simp only [j];omega
  have h : offset y (-i-1) + (j.rev.val:ℤ) = -k-1 := by
    have ei : offset z i = -offset y (-i) := offset_rev τ y i
    have es : (z i).1 = (y (-i-1)).1 := rfl
    rw [offset_pred,Fin.val_rev]
    have hv := j.isLt
    omega
  rw [rev,← h,stitch_point y (-i-1) j.rev]
  change stitch z k = _
  rw [← ej,stitch_point]
  rfl

lemma ExactCuts.rev (h : ExactCuts E y) (he : ∀ x, Line.rev τ x ∈ E ↔ x ∈ E) :
    ExactCuts E (Line.rev (reflected τ) y) := by
  intro k
  rw [stitch_rev,show Line.roll k (Line.rev τ (stitch y)) =
    Line.rev τ (Line.roll (-k) (stitch y)) by rw [rev_roll,neg_neg],he,h]
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨-j,by rw [offset_rev,neg_neg,hj,neg_neg]⟩
  · rintro ⟨j,hj⟩
    rw [offset_rev] at hj
    exact ⟨-j,by omega⟩

lemma Legal.rev (h : Legal len E y) (he : ∀ x, Line.rev τ x ∈ E ↔ x ∈ E)
    (hl : ∀ a, len (τ a) = len a) : Legal len E (Line.rev (reflected τ) y) :=
  ⟨by rw [stitch_rev]; exact h.1.rev hl,h.2.rev he⟩

lemma admitted_center (h : Legal len E p.1) :
    center (duration len) p ∈ Admitted len E :=
  ⟨h.roll _,(center_valid (p := p) h.good).2⟩

lemma admitted_stable (he : ∀ x, rev τ x ∈ E ↔ x ∈ E) (hl : ∀ a, len (τ a) = len a) :
    Stable (view (duration len) (reflected τ)) (Admitted len E) := by
  refine ⟨fun p hp t => ?_,fun p hp => ?_⟩
  · exact admitted_center (p := (p.1,p.2+t)) hp.1
  · exact admitted_center (p := turn (reflected τ) p) (hp.1.rev he hl)

lemma expand_change (h : Good len (stitch p.1)) (n : ℤ) :
    expand len (change (duration len) n p) = expand len p := by
  simp only [expand,change,stitch_roll,← stitch_pos]
  exact center_change (p := (stitch p.1,p.2)) h _

lemma expand_moves (hp : p ∈ Admitted len E) (s : ℝ) :
    expand len (translate (duration len) s p) = translate len s (expand len p) := by
  change expand len (change (duration len) (index (duration len) (p.1,p.2+s)) (p.1,p.2+s)) = _
  rw [expand_change (p := (p.1,p.2+s)) hp.1.1]
  exact (translate_center (p := (stitch p.1,p.2)) hp.1.1 s).symm

lemma expand_flips (hp : p ∈ Admitted len E) (hl : ∀ a, len (τ a) = len a) :
    expand len (reflect (duration len) (reflected τ) p) = reflect len τ (expand len p) := by
  have h : Good len (stitch (turn (reflected τ) p).1) := by
    rw [turn,stitch_rev]
    exact hp.1.1.rev hl
  rw [reflect,center,expand_change (p := turn (reflected τ) p) h]
  rw [expand,turn,stitch_rev]
  exact (reflect_center (p := (stitch p.1,p.2)) hp.1.1 hl).symm

lemma ExactCuts.reach_eq (h : ExactCuts E y) (len : A → ℝ) :
    reach len E (stitch y) = roof (duration len) y := by
  have hn : 0 < offset y 1 := by simpa using offset_mono y (show 0 < (1:ℤ) by decide)
  have he : Line.roll (offset y 1) (stitch y) ∈ E := (h _).mpr ⟨1,rfl⟩
  have hm (j : ℤ) (hj : 0 < j) (h' : Line.roll j (stitch y) ∈ E) : offset y 1 ≤ j := by
    obtain ⟨k,rfl⟩ := (h _).mp h'
    have hk : (0:ℤ) < k := (offset_mono y).lt_iff_lt.mp (by simpa using hj)
    exact (offset_mono y).monotone (by omega)
  rw [reach,successor_eq hn he hm,stitch_pos,pos_one]

end Line
end RenewalSymmetry.Palm
