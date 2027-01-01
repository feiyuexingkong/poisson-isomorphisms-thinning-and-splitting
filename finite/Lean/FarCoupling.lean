module

public import ExtremeReach

@[expose] public section

/-! # A count coupling with exactly the compulsory singleton masses -/
open MeasureTheory Set Filter Function Real PoissonGroups
open scoped Topology
noncomputable section
namespace FinitePoissonSplitting
namespace Closing


def far (a b : ℝ) (K R M : ℕ) : Table :=
  fun i j => join (rows a b K R M) (totals a b K R M) i j + bank a b R M i j

def boundary (a b : ℝ) (K : ℕ) := poissonTail (a+b) (K+2) - poissonTail a (K+1)
def upperRows (a b : ℝ) (K i : ℕ) :=
  if i < K then 0 else if i = K then boundary a b K else mass a i
def upperInput (a b : ℝ) (K n : ℕ) := if K+2 ≤ n then mass (a+b) n else 0
def upperSingles (a b : ℝ) (K i : ℕ) := if K < i then max (-delta a b i) 0 else 0
def matchMass (a b : ℝ) (K R M j : ℕ) :=
  ∑' i, join (rows a b K R M) (totals a b K R M) i j

variable {a b : ℝ} {K R M i j n : ℕ}

namespace TailData
variable (h : TailData a b K R M)
include h

lemma far_nonneg (i j : ℕ) : 0 ≤ far a b K R M i j :=
  add_nonneg (overlap_nonneg ..) (bank_nonneg h.pa.le h.pb.le _ _ _ _)

lemma far_zero (i : ℕ) : far a b K R M i 0 = 0 := by
  rw [far,h.couple.no_zero,bank,high,ite_eq_right (by omega),mul_zero,add_zero]

lemma far_row (i : ℕ) : HasSum (far a b K R M i) (upperRows a b K i) := by
  have f := (h.couple.row i).add (bank_row a b R M i)
  have e : rows a b K R M i - rows a b K R M (i+1) + foldRow a R i * poissonTail b (M+1) =
      upperRows a b K i := by
    rw [rows,rows,foldRow,rawA,rawA,upperRows]
    rcases lt_trichotomy i K with u|u|u
    · rw [ite_eq_left u,ite_eq_left u.le,ite_eq_left (show i+1 ≤ K by omega)]
      ring
    · subst i
      simp [boundary]
      ring
    · rw [ite_eq_right u.not_ge,ite_eq_right (show ¬i+1 ≤ K by omega),
        ite_eq_right u.not_gt,ite_eq_right u.ne',poissonTail_succ a i]
      ring
  rw [e] at f
  exact f

lemma far_diag (n : ℕ) : diag (far a b K R M) n = upperInput a b K n := by
  unfold far
  rw [diag_add,h.couple.diagonal,upperInput]
  split
  · next e => rw [h.total_diff e,sub_add_cancel]
  · next e =>
    rw [h.total_initial (show n ≤ K+2 by omega),h.total_initial (by omega),sub_self,
      bank_diag_small h.pa.le h.pb.le (by have := h.Klt; omega),add_zero]

lemma far_single (i : ℕ) : far a b K R M i 1 = upperSingles a b K i := by
  rw [far,bank,high,ite_eq_right (show ¬ M < 1 by have := h.Mthree;omega),mul_zero,
    add_zero,upperSingles]
  split
  · next e => exact h.match_single e
  · next e =>
    rw [h.couple.singleton,h.row_initial (not_lt.mp e),h.total_initial (by omega),
      sub_self,max_self]

lemma match_le (i : ℕ) (hj : 3 ≤ j) :
    join (rows a b K R M) (totals a b K R M) i j ≤ mass a i := by
  rcases (overlap_nonneg (rows a b K R M i) (rows a b K R M (i+1))
    (totals a b K R M (i+j)) (totals a b K R M (i+j+1))).eq_or_lt with w|w
  · exact w.ge.trans (mass_nonneg h.pa.le i)
  have t := h.outside w hj
  have e : K < i := by
    have d : (K:ℝ) < i := by linarith [h.key.2,h.high,h.large]
    exact_mod_cast d
  have g := h.far_row i
  rw [upperRows,ite_eq_right e.not_gt,ite_eq_right e.ne'] at g
  exact (le_add_of_nonneg_right (bank_nonneg h.pa.le h.pb.le R M i j)).trans
    ((g.summable.le_tsum j (fun _ _ => h.far_nonneg _ _)).trans_eq g.tsum_eq)

lemma match_sum (hj : 3 ≤ j) :
    HasSum (fun i => join (rows a b K R M) (totals a b K R M) i j)
      (matchMass a b K R M j) :=
  (Summable.of_nonneg_of_le (fun _ => overlap_nonneg ..)
    (fun i => h.match_le i hj) (mass_summable a)).hasSum

lemma far_col (hj : 3 ≤ j) :
    HasSum (fun i => far a b K R M i j) (matchMass a b K R M j + high b M j) :=
  (h.match_sum hj).add (bank_col h.pa.le b R M j)

end TailData

end Closing
end FinitePoissonSplitting
