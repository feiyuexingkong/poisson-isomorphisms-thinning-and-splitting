module

public import MidMove

@[expose] public section

/-!
# Count table for the entire middle interval

The larger intensity is 87/125 of the total. The first two layers
use a location-dependent singleton and send every input pair intact
to the first process. The three-point layer will correct both
singleton laws. Only one type of trial will be needed later.
-/
open Real PoissonGroups
noncomputable section
namespace FinitePoissonSplitting
namespace Mid

open Lower

def a (t : ℝ) := 87/125*t
def b (t : ℝ) := 38/125*t
def v (t : ℝ) := exp (b t) - 1
def u (t : ℝ) := t - v t
def d (t : ℝ) := exp (a t) - 1 - u t - expTerm t 2
def g (t : ℝ) := 3/2*t - 1343/250
def free (t : ℝ) := expTerm t 3 - d t

lemma total (t : ℝ) : a t + b t = t := by unfold a b; ring

def bare (t : ℝ) : Table := fun i j =>
  expTerm (a t) i * expTerm (b t) j + adjust (a t) i j + adjust (b t) j i

def change (t : ℝ) : Table := patch
  (g t - bare t 2 3) (-bare t 2 5)
  (-bare t 3 3) (-bare t 3 4) (-bare t 3 5) (-bare t 4 3)
  (-bare t 5 3) (-bare t 5 4) (u t - bare t 2 1) (b t - v t) (-d t)

def table (t : ℝ) : Table := fun i j => bare t i j + change t i j

def Segment (t : ℝ) := 3586/1000 ≤ t ∧ t ≤ 4159/1000

variable {t : ℝ} {i j : ℕ}

namespace Segment
variable (h : Segment t)
include h

lemma tp : 0 < t := by linarith [h.1]
lemma apos : 0 < a t := by rw [a]; linarith [h.1]
lemma bpos : 0 < b t := by rw [b]; linarith [h.1]
lemma al : 2 < a t := by rw [a]; linarith [h.1]
lemma au : a t < 3 := by rw [a]; linarith [h.2]
lemma bl : 1 < b t := by rw [b]; linarith [h.1]
lemma bu : b t < 2 := by rw [b]; linarith [h.2]
lemma ppos (n : ℕ) : 0 < expTerm t n := expTerm_pos h.tp _

lemma row (i : ℕ) : HasSum (table t i) (exp (b t) * expTerm (a t) i) := by
  have v : HasSum (change t i) 0 := patch_row _ _ _ _ _ _ _ _ _ _ _ _
  have r := ((((expTerm_hasSum (b t)).mul_left (expTerm (a t) i)).add
    (adjust_row (a t) i)).add (adjust_col h.bpos (by linarith [h.bu]) i)).add v
  rw [add_zero,add_zero,add_zero,mul_comm (expTerm (a t) i)] at r
  exact r

lemma col (j : ℕ) : HasSum (fun i => table t i j) (exp (a t) * expTerm (b t) j) := by
  have v : HasSum (fun i => change t i j) 0 := patch_col _ _ _ _ _ _ _ _ _ _ _ _
  have r := ((((expTerm_hasSum (a t)).mul_right (expTerm (b t) j)).add
    (adjust_col h.apos (by linarith [h.au]) j)).add (adjust_row (b t) j)).add v
  rw [add_zero,add_zero,add_zero] at r
  exact r

end Segment

lemma diagonal (t : ℝ) (n : ℕ) : diag (table t) n = expTerm t n := by
  have v : diag (change t) n = 0 := patch_diag _ _ _ _ _ _ _ _ _ _ _ _
  unfold table bare
  rw [diag_add,diag_add,diag_add,diag_flip (adjust (b t)),adjust_diag,adjust_diag,
    v,add_zero,add_zero,add_zero]
  exact (expTerm_add (a t) (b t) n).trans (by rw [total])

lemma highL (t : ℝ) (hi : 5 < i) (j : ℕ) :
    table t i j = expTerm (a t) i * expTerm (b t) j + adjust (a t) i j := by
  have w : change t i j = 0 := patch_highL _ _ _ _ _ _ _ _ _ _ _ hi _
  rw [table,bare,adjust_right (b t) j (j := i) (by omega),w,add_zero,add_zero]

lemma highR (t : ℝ) (i : ℕ) (hj : 5 < j) :
    table t i j = expTerm (b t) j * expTerm (a t) i + adjust (b t) j i := by
  have w : change t i j = 0 := patch_highR _ _ _ _ _ _ _ _ _ _ _ _ hj
  rw [table,bare,adjust_right (a t) i (j := j) (by omega),w,add_zero,add_zero,mul_comm]

lemma high_pos {s r : ℝ} (hs : 1 < s) (hr : 0 < r) (ur : r < 3) (hi : 5 < i) (j : ℕ) :
    0 ≤ expTerm r i * expTerm s j + adjust r i j := by
  obtain ⟨x,y,z⟩ := adjust_hi r (show 3 ≤ i by omega)
  have p : 0 < s := by linarith
  match j with
  | 0 => rw [expTerm_zero,mul_one,x,add_neg_cancel]
  | 1 =>
    rw [y]
    exact add_nonneg (mul_nonneg (expTerm_pos hr _).le (expTerm_pos p _).le)
      (add_pos (expTerm_pos hr _) (expTerm_pos hr _)).le
  | 2 =>
    rw [z,← sub_eq_add_neg]
    have u : (6:ℝ) ≤ i := by exact_mod_cast hi
    have m : 1/2 ≤ expTerm s 2 := by norm_num [expTerm,Nat.factorial]; nlinarith
    linarith [expTerm_succ r i,mul_le_mul_of_nonneg_left m (expTerm_pos hr i).le,
      mul_le_mul_of_nonneg_right u (expTerm_pos hr (i+1)).le,
      mul_lt_mul_of_pos_right ur (expTerm_pos hr i),expTerm_pos hr (i+1)]
  | _ + 3 =>
    rw [adjust,add_zero]
    exact mul_nonneg (expTerm_pos hr _).le (expTerm_pos p _).le

lemma axes (t : ℝ) : table t 0 0 = 1 ∧ table t 1 0 = u t ∧ table t 0 1 = v t ∧
    table t 2 0 = expTerm t 2 ∧ table t 0 2 = 0 ∧ table t 1 1 = 0 ∧
    table t 3 0 = d t ∧ table t 0 3 = 0 ∧ table t 2 1 = u t := by
  norm_num [table,bare,change,patch,adjust,due,t3,t4,tail3,tail4,Lower.v,
    d,u,v,a,b,expTerm,Nat.factorial,x,z]
  (repeat' constructor) <;> ring

lemma high_axes (t : ℝ) (hn : 4 ≤ i) : table t i 0 = 0 ∧ table t 0 i = 0 := by
  have v : change t i 0 = 0 := by
    by_cases p : 5 < i
    · exact patch_highL _ _ _ _ _ _ _ _ _ _ _ p _
    push Not at p
    interval_cases i <;> rfl
  have u : change t 0 i = 0 := by
    by_cases p : 5 < i
    · exact patch_highR _ _ _ _ _ _ _ _ _ _ _ _ p
    push Not at p
    interval_cases i <;> rfl
  simp only [table,bare,v,u,expTerm_zero,mul_one,one_mul,
    adjust_right (a t) 0 (show 3 ≤ i by omega),adjust_right (b t) 0 (show 3 ≤ i by omega),
    (adjust_hi (a t) (show 3 ≤ i by omega)).1,(adjust_hi (b t) (show 3 ≤ i by omega)).1,
    add_zero,add_neg_cancel,and_self]

lemma t7 (r : ℝ) : expTail r 7 = tail4 r - w r - expTerm r 5 - expTerm r 6 := by
  have e := t6 r
  rw [expTail_step r 6] at e
  linarith

end Mid
end FinitePoissonSplitting
