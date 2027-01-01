module

public import PartitionReduction

@[expose] public section

/-!
# Polynomial binary lengths for the reduction and the certificate
-/
open MeasureTheory Set Filter IIDCloud
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Tori
open TV Counts

namespace IntegerStar

variable {K : Type*} [Fintype K] (D : IntegerStar K)

/-- Each integer occupies a binary block of the specified width.
Count one delimiter per block. -/
def inputSize (width : K → ℕ) := ∑ i, (width i + 1)

def fits (width : ℕ) := D.a < 2 ^ width ∧ D.c < 2 ^ width ∧
  (∀ i, D.b i < 2 ^ width) ∧ D.den < 2 ^ width

lemma card_le_input (width : K → ℕ) : Fintype.card K ≤ inputSize width := by
  simp [inputSize,Finset.sum_add_distrib]

lemma width_le_input (width : K → ℕ) (i : K) : width i ≤ inputSize width := by
  have l := Finset.single_le_sum (f := fun j => width j + 1)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  exact (Nat.le_succ _).trans l

lemma sum_width (u width : K → ℕ) (p : ∀ i, u i < 2 ^ width i) :
    ∑ i, u i < 2 ^ (2 * inputSize width) := by
  let n := inputSize width
  have v (i : K) : u i ≤ 2^n := (p i).le.trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) (width_le_input width i))
  have a : ∑ i, u i ≤ Fintype.card K * 2^n := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => v i)
  have b : Fintype.card K < 2^n := (card_le_input width).trans_lt Nat.lt_two_pow_self
  rw [two_mul,pow_add]
  exact a.trans_lt (Nat.mul_lt_mul_of_pos_right b (by positivity))

lemma fits_of_den {n : ℕ} (h : D.den < 2 ^ n) : D.fits n := by
  have a : D.a ≤ D.den := by unfold den; omega
  have b : (∑ i, D.b i) ≤ D.den := by unfold den; omega
  have c : D.c ≤ D.den := by unfold den; omega
  exact ⟨a.trans_lt h,c.trans_lt h,fun i => (Finset.single_le_sum (f := D.b)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_lt (b.trans_lt h),h⟩

theorem length [Nonempty K] (u : K → ℕ) (h : ∀ i, 0 < u i)
    (width : K → ℕ) (p : ∀ i, u i < 2 ^ width i) :
    let n := inputSize width
    (reduction u h).fits (2*n + 4) ∧
      (Fintype.card K + 3) * (2*n + 4 + 1) ≤ (n + 3) * (2*n + 5) ∧
      Fintype.card K ≤ n := by
  intro n
  refine ⟨(reduction u h).fits_of_den ?_,?_,card_le_input width⟩
  · rw [den_reduction,pow_add]
    have e : ∑ i, u i < 2 ^ (2 * n) := sum_width _ _ p
    omega
  · exact Nat.mul_le_mul_right _ (Nat.add_le_add_right (card_le_input width) 3)

/-- Partial sums on both sides of a proposed partition are bounded by
the denominator. The four verifier comparisons need two extra bits. -/
lemma comparison_width {n x : ℕ} (p : D.fits n) (q : x ≤ D.den) :
    2*x + D.a < 2^(n+2) ∧ x + 2*D.a < 2^(n+2) := by
  obtain ⟨a,_,_,b⟩ := p
  rw [pow_add]
  omega

end IntegerStar
end Tori
end EquivariantThinning
