module

public import PalmSuspension
public import Mathlib.Order.Int.LeastGreatest

@[expose] public section

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry.Palm


/-! Coordinates of a two-sided sequence of intervals. A record can carry
extra marks. Only its real-valued length enters the coordinates. -/

namespace Line

variable {A B : Type*}

abbrev Series (A : Type*) := ℤ → A
abbrev State (A : Type*) := Series A × ℝ

/-- Re-root at the left endpoint of interval n. -/
def roll (n : ℤ) (x : Series A) : Series A := fun i => x (n + i)

@[simp] lemma roll_zero (x : Series A) : roll 0 x = x := by ext; simp [roll]

lemma roll_add (n k : ℤ) (x : Series A) :
    roll k (roll n x) = roll (n + k) x := by ext; simp [roll, add_assoc]

@[simp] lemma roll_neg (n : ℤ) (x : Series A) : roll (-n) (roll n x) = x := by
  rw [roll_add, add_neg_cancel, roll_zero]

variable (len : A → ℝ)

def roof (x : Series A) := len (x 0)

def pos (x : Series A) (i : ℤ) : ℝ :=
  i.inductionOn' (motive := fun _ => ℝ) 0 0 (fun k _ h => h + len (x k))
    (fun k _ h => h - len (x (k-1)))

@[simp] lemma pos_zero (x : Series A) : pos len x 0 = 0 := Int.inductionOn'_self

lemma pos_succ (x : Series A) (i : ℤ) : pos len x (i+1) = pos len x i + len (x i) := by
  by_cases hi : 0 ≤ i
  · exact Int.inductionOn'_add_one hi
  · have : pos len x (i+1-1) = pos len x (i+1) - len (x (i+1-1)) :=
      Int.inductionOn'_sub_one (by omega : i+1 ≤ 0)
    rw [add_sub_cancel_right] at this
    exact (eq_sub_iff_add_eq.mp this).symm

lemma pos_pred (x : Series A) (i : ℤ) : pos len x (i-1) = pos len x i - len (x (i-1)) := by
  rw [eq_sub_iff_add_eq, ← pos_succ, sub_add_cancel]

@[simp] lemma pos_one (x : Series A) : pos len x 1 = roof len x := by
  simpa [roof] using pos_succ len x 0

lemma pos_roll (x : Series A) (n i : ℤ) : pos len (roll n x) i = pos len x (n+i) - pos len x n := by
  induction i using Int.inductionOn' (b := 0) with
  | zero => simp
  | succ i _ ih =>
    rw [pos_succ, ih, ← add_assoc, pos_succ]
    simp only [roll]
    abel
  | pred i _ ih =>
    rw [pos_pred, ih, ← add_sub_assoc, pos_pred]
    simp only [roll, ← add_sub_assoc]
    abel

def Good (x : Series A) : Prop :=
  (∀ i, 0 < len (x i)) ∧ (∀ r, ∃ i, r < pos len x i) ∧ (∀ r, ∃ i, pos len x i < r)

def Valid (p : State A) := Good len p.1 ∧ p.2 ∈ Ico 0 (roof len p.1)

def point (p : State A) (i : ℤ) := pos len p.1 i - p.2

variable {len} {x : Series A}

lemma Good.mono (hx : Good len x) : StrictMono (pos len x) :=
  strictMono_int_of_lt_succ fun i => by rw [pos_succ]; exact lt_add_of_pos_right _ (hx.1 i)

lemma Good.roll (hx : Good len x) (n : ℤ) : Good len (Line.roll n x) := by
  refine ⟨fun i => hx.1 (n+i), fun r => ?_, fun r => ?_⟩
  · obtain ⟨i,hi⟩ := hx.2.1 (r + pos len x n)
    exact ⟨i-n, by rw [pos_roll, add_sub_cancel, lt_sub_iff_add_lt]; exact hi⟩
  · obtain ⟨i,hi⟩ := hx.2.2 (r + pos len x n)
    exact ⟨i-n, by rw [pos_roll, add_sub_cancel, sub_lt_iff_lt_add]; exact hi⟩

lemma interval_unique {i j : ℤ} {r : ℝ} (h : StrictMono (pos len x))
    (hi : r ∈ Ico (pos len x i) (pos len x (i+1)))
    (hj : r ∈ Ico (pos len x j) (pos len x (j+1))) : i = j := by
  rcases lt_trichotomy i j with hlt|he|hgt
  · exact False.elim ((hi.2.trans_le ((h.monotone (by omega : i+1 ≤ j)).trans hj.1)).false)
  · exact he
  · exact False.elim ((hj.2.trans_le ((h.monotone (by omega : j+1 ≤ i)).trans hi.1)).false)

lemma Good.tile (hx : Good len x) (r : ℝ) :
    ∃! i, r ∈ Ico (pos len x i) (pos len x (i+1)) := by
  obtain ⟨j,hj⟩ := hx.2.1 r
  obtain ⟨k,hk⟩ := hx.2.2 r
  obtain ⟨i,hi,hu⟩ := Int.exists_greatest_of_bdd (P := fun i => pos len x i ≤ r)
    ⟨j,fun n hn => (hx.mono.lt_iff_lt.mp (hn.trans_lt hj)).le⟩ ⟨k,hk.le⟩
  have hr : r < pos len x (i+1) :=
    lt_of_not_ge fun h => (show ¬ i+1 ≤ i by omega) (hu _ h)
  exact ⟨i,⟨hi,hr⟩,fun _ h => interval_unique hx.mono h ⟨hi,hr⟩⟩

lemma Good.finite (hx : Good len x) (s r : ℝ) :
    {i | pos len x i - s ∈ Icc (-r) r}.Finite := by
  obtain ⟨j,hj⟩ := hx.2.1 (r+s)
  obtain ⟨k,hk⟩ := hx.2.2 (-r+s)
  refine (finite_Icc k j).subset fun i hi => ?_
  exact ⟨(hx.mono.lt_iff_lt.mp (hk.trans_le (le_sub_iff_add_le.mp hi.1))).le,
    (hx.mono.lt_iff_lt.mp ((sub_le_iff_le_add.mp hi.2).trans_lt hj)).le⟩

variable [MeasurableSpace A]

@[fun_prop] lemma roll_meas (i : ℤ) : Measurable (roll (A := A) i) :=
  Measurable.of_eval fun j => measurable_pi_apply (i+j)

@[fun_prop] lemma roof_meas (hl : Measurable len) : Measurable (roof len) :=
  hl.comp (measurable_pi_apply 0)

@[fun_prop] lemma pos_meas (hl : Measurable len) (i : ℤ) :
    Measurable fun x => pos len x i := by
  induction i using Int.inductionOn' (b := 0) with
  | zero => simp
  | succ i _ ih => simp_rw [pos_succ]; exact ih.add (hl.comp (measurable_pi_apply _))
  | pred i _ ih => simp_rw [pos_pred]; exact ih.sub (hl.comp (measurable_pi_apply _))

@[fun_prop] lemma point_meas (hl : Measurable len) (i : ℤ) :
    Measurable fun p => point len p i :=
  ((pos_meas hl i).comp measurable_fst).sub measurable_snd

end Line
end RenewalSymmetry.Palm
