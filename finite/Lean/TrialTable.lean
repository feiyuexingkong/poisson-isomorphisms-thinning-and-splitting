module

public import LayerRoles
public import TrialSum

@[expose] public section

/-! # Three prescribed count marginals and the success budget -/
open MeasureTheory Set Filter Function IIDCloud PoissonGroups EquivariantThinning.Cube
open UniversalPoisson.Codes
noncomputable section
namespace FinitePoissonSplitting
namespace Roles


open Trial

variable {n i j : ℕ} {p q r : ℕ → ℝ} {t f g : Table}

def rowEnd (t : Table) (i : ℕ) := t i 0
def colEnd (t : Table) (j : ℕ) := t 0 j

def cut (t : Table) (i j : ℕ) := if 0 < i ∧ 0 < j then t i j else 0

open Classical in
lemma cut_slice (t : Table) (n : ℕ) (i : Slot n) :
    slice (cut t) n i = if Proper i then slice t n i else 0 := by
  unfold slice cut Proper
  split <;> split <;> first | rfl | omega

lemma split_slice (t : Table) (hn : 0 < n) (i : Slot n) :
    slice t n i = ((if i = tail n then rowEnd t n else 0) +
      (if i = head n then colEnd t n else 0)) + slice (cut t) n i := by
  rw [cut_slice]
  by_cases h : Proper i
  · simp [h,(proper_ne h).1,(proper_ne h).2]
  rw [ite_eq_right h]
  rcases (nonproper _).mp h with rfl|rfl
  · simp [slice,head_tail hn,head_val,colEnd]
  · simp [slice,(head_tail hn).symm,tail_val,rowEnd]

lemma split_diag (t : Table) (hn : 0 < n) :
    diag t n = (rowEnd t n + colEnd t n) + diag (cut t) n := by
  have e (s : Table) : ∑ i, slice s n i = diag s n := (initial_terminal n).fold s
  rw [← e,← e,Finset.sum_congr rfl (fun i _ => split_slice t hn i)]
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

lemma diag_ge (ht : ∀ i j, 0 ≤ t i j) (i j : ℕ) :
    t i j ≤ diag t (i+j) := by
  have h := Finset.single_le_sum (s := Finset.range (i+j+1))
    (f := fun k => t k (i+j-k)) (fun _ _ => ht _ _) (Finset.mem_range.mpr (show i < i+j+1 by omega))
  rw [Nat.add_sub_cancel_left] at h
  exact h

structure TableLaw (p q r : ℕ → ℝ) (t : Table) : Prop where
  sp : Summable p
  sq : Summable q
  sr : Summable r
  nonneg : ∀ i j, 0 ≤ t i j
  row : ∀ i, HasSum (t i) (q i)
  col : ∀ j, HasSum (fun i => t i j) (r j)
  diagonal : ∀ n, diag t n = p n
  single : t 1 0 = 0 ∨ t 1 0 = p 1

structure Credits (p u : ℕ → ℝ) (f : Table) : Prop where
  nonneg : ∀ i j, 0 ≤ f i j
  axis : ∀ i, f i 0 = 0
  row : ∀ i, HasSum (f i) (need (p i) (u i))

def fee (p u : ℕ → ℝ) (f : Table) (i j : ℕ) :=
  f i j / chance (u i / p i) i

def costs (p : ℕ → ℝ) (t f g : Table) (i j : ℕ) :=
  fee p (rowEnd t) f i j + fee p (colEnd t) (fun j i => g i j) j i

structure Plan (p q r : ℕ → ℝ) (t f g : Table) : Prop extends TableLaw p q r t where
  left : Credits p (rowEnd t) f
  right : Credits p (colEnd t) (fun j i => g i j)
  success : ∀ i j, 0 < i → 0 < j → f i j + g i j ≤ t i j
  budget : ∀ n, 2 ≤ n → diag (costs p t f g) n ≤ p n - (rowEnd t n + colEnd t n)

namespace TableLaw
variable (H : TableLaw p q r t)
include H

lemma p0 : t 0 0 = p 0 := by simpa [diag] using H.diagonal 0
lemma p_nonneg (n) : 0 ≤ p n :=
  (H.diagonal n) ▸ Finset.sum_nonneg fun _ _ => H.nonneg _ _
lemma q_nonneg (n) : 0 ≤ q n := by
  rw [← (H.row n).tsum_eq]; exact tsum_nonneg fun _ => H.nonneg _ _
lemma r_nonneg (n) : 0 ≤ r n := by
  rw [← (H.col n).tsum_eq]; exact tsum_nonneg fun _ => H.nonneg _ _

lemma row_bound (i) : rowEnd t i ≤ p i := by
  simpa [H.diagonal,rowEnd] using diag_ge H.nonneg i 0

lemma col_bound (j) : colEnd t j ≤ p j := by
  simpa [H.diagonal,colEnd] using diag_ge H.nonneg 0 j

lemma two_end (hn : 0 < n) : rowEnd t n + colEnd t n ≤ p n := by
  rw [← H.diagonal,split_diag _ hn]
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => ?_)
  unfold cut
  split
  · exact H.nonneg _ _
  · exact le_rfl

lemma single_sum : t 1 0 + t 0 1 = p 1 := by
  simpa [diag,Finset.sum_range_succ,add_comm] using H.diagonal 1

lemma swap : TableLaw p r q (fun i j => t j i) := by
  refine ⟨H.sp,H.sr,H.sq,fun _ _ => H.nonneg _ _,H.col,H.row,
    fun n => (diag_flip t n).trans (H.diagonal n),?_⟩
  rcases H.single with h|h
  · right; linarith [H.single_sum]
  · left; linarith [H.single_sum]

lemma row_fraction (i) :
    0 ≤ rowEnd t i / p i ∧ rowEnd t i / p i ≤ 1 := by
  refine ⟨div_nonneg (H.nonneg _ _) (H.p_nonneg i),?_⟩
  rcases (H.p_nonneg i).eq_or_lt with e|e
  · simp [← e]
  · exact (div_le_one e).mpr (H.row_bound i)

end TableLaw

namespace Credits
variable {u : ℕ → ℝ} (F : Credits p u f)
include F

lemma upper (i j) : f i j ≤ need (p i) (u i) :=
  ((F.row i).summable.le_tsum j (fun _ _ => F.nonneg _ _)).trans_eq (F.row i).tsum_eq

lemma active (h : 0 < f i j) : 0 < j ∧ 0 < u i ∧ u i < p i := by
  have a := lt_of_lt_of_le h (F.upper i j)
  have b : j ≠ 0 := fun e => by subst j; rw [F.axis] at h; exact lt_irrefl _ h
  exact ⟨Nat.pos_of_ne_zero b,by unfold need at a; split at a <;> grind⟩
end Credits

end Roles
end FinitePoissonSplitting
