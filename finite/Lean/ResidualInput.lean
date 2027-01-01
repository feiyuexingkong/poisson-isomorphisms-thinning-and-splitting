module

public import DiscreteTail

@[expose] public section

/-! # Input remaining after the high columns have been reserved -/
open MeasureTheory Set Filter Function Real PoissonGroups
open scoped Topology
noncomputable section
namespace FinitePoissonSplitting
namespace Closing


variable {a b : ℝ} {R M i j n : ℕ}

lemma bank_diag_small (ha : 0 ≤ a) (hb : 0 ≤ b) (h : n ≤ R+M) :
    diag (bank a b R M) n = 0 := by
  rw [← bankTail_diff ha hb,bankTail_small a b (show n ≤ R+M+1 by omega),
    bankTail_small a b (show n+1 ≤ R+M+1 by omega),sub_self]

lemma bank_cell (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : 3 ≤ M)
    (hn : R+M < n) (j : ℕ) (hj : j ≤ n) :
    (if j = 0 then mass b 0 * mass a n else 0) +
    (if j = 3 then mass b 3 * mass a (n-3) else 0) -
    (if j = n-R then mass b (n-R) else 0) ≤
      mass b j * mass a (n-j) - bank a b R M (n-j) j := by
  rw [bank]
  by_cases h : M < j
  · rw [high,ite_eq_left h,ite_eq_right (show j ≠ 0 by omega),
      ite_eq_right (show j ≠ 3 by omega)]
    rcases lt_trichotomy (n-j) R with e|e|e
    · rw [foldRow_small a e,ite_eq_right (show j ≠ n-R by omega)]
      linarith [mul_nonneg (mass_nonneg hb j) (mass_nonneg ha (n-j))]
    · rw [ite_eq_left (show j = n-R by omega),← show j=n-R by omega]
      linarith [mul_nonneg (mass_nonneg hb j) (mass_nonneg ha (n-j)),
        mul_le_of_le_one_left (mass_nonneg hb j) (foldRow_le ha R (n-j))]
    · rw [foldRow_large a e,ite_eq_right (show j ≠ n-R by omega)]
      linarith
  rw [high,ite_eq_right h,mul_zero,ite_eq_right (show j ≠ n-R by omega)]
  split_ifs <;> first | omega | subst j; simp | linarith [mul_nonneg (mass_nonneg hb j) (mass_nonneg ha (n-j))]

def ReserveFits (a b : ℝ) (R M : ℕ) : Prop :=
  ∀ j, M < j → mass b j ≤ mass b 0 * mass a (R+j)

lemma residual_high (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : 3 ≤ M)
    (c : ReserveFits a b R M) (hn : R+M < n) :
    mass b 3 * mass a (n-3) ≤ mass (a+b) n - diag (bank a b R M) n := by
  have h := Finset.sum_le_sum (s := Finset.range (n+1))
    (fun j hj => bank_cell ha hb hm hn j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite_eq',
    Finset.sum_ite_eq',Finset.sum_ite_eq',ite_eq_left (Finset.mem_range.mpr (show 0 < n+1 by omega)),
    ite_eq_left (Finset.mem_range.mpr (show 3 < n+1 by omega)),
    ite_eq_left (Finset.mem_range.mpr (show n-R < n+1 by omega)),Finset.sum_sub_distrib,mass_add,add_comm b a] at h
  have u := c (n-R) (by omega)
  rw [Nat.add_sub_of_le (show R ≤ n by omega)] at u
  rw [← diag_flip,diag]
  linarith

lemma residual_atom (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : 3 ≤ M)
    (c : ReserveFits a b R M) (hn : 3 ≤ n) :
    mass b 3 * mass a (n-3) ≤ mass (a+b) n - diag (bank a b R M) n := by
  rcases le_or_gt n (R+M) with h|h
  · rw [bank_diag_small ha hb h, sub_zero, add_comm a b,← mass_add]
    exact Finset.single_le_sum (f := fun i => mass b i * mass a (n-i)) (fun _ _ => mul_nonneg (mass_nonneg hb _)
      (mass_nonneg ha _)) (Finset.mem_range.mpr (show 3 < n+1 by omega))
  exact residual_high ha hb hm c h

end Closing
end FinitePoissonSplitting
