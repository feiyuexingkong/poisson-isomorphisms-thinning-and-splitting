module

public import PairNetwork

@[expose] public section

/-!
# Averaging over the two orders of each input

The rate a(i,j) is the probability that the first point wins on the
ordered label pair (i,j). On the diagonal this rate counts only half
of the singleton output, since either point may win.
-/
open Set MeasureTheory
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Tori
namespace Family
open Flow
variable {I S : Type*} [Fintype I] [MeasurableSpace S]
variable {F : Family I S} {d : Decisions I} {M : Matrix I}
variable {a : I → I → ℝ}

structure Rates (F : Family I S) (a : I → I → ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ a i j
  bound : ∀ i j, a i j + a j i ≤ 1
  rigid : ∀ i j, F.edge i j → a i j = 0 ∨ a i j = 1

lemma Rates.le_one (h : F.Rates a) (i j : I) : a i j ≤ 1 :=
  (le_add_of_nonneg_right (h.nonneg j i)).trans (h.bound i j)

def pay (M : Matrix I) (i j : I) :=
  M (i,j) (some i) + if j = i then 0 else M (j,i) (some i)

def rate (F : Family I S) (M : Matrix I) (i j : I) :=
  pay M i j / (2 * (F.w i * F.w j))

def amount (F : Family I S) (a : I → I → ℝ) (i : I) :=
  ∑ j, 2 * (F.w i * F.w j) * a i j

lemma Routed.two (h : F.Routed d M) (i j : I) (ne : i ≠ j) :
    M (i,j) (some i) + M (i,j) (some j) ≤ F.w i * F.w j := by
  have e : some i ≠ some j := by simpa using ne
  rw [← Finset.sum_pair e]
  have t : ∑ z, M (i,j) z = F.w i * F.w j := h.row _
  rw [← t]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun z _ _ => h.nonneg _ _)

lemma Routed.pay_bound (h : F.Routed d M) (i j : I) :
    pay M i j + pay M j i ≤ 2 * (F.w i * F.w j) := by
  by_cases e : i = j
  · subst j
    simp only [pay,ite_true,add_zero]
    linarith only [h.bound i i (some i)]
  · simp only [pay,ite_eq_right e,ite_eq_right (Ne.symm e)]
    linarith only [h.two i j e,h.two j i (Ne.symm e)]

lemma Routed.rates (h : F.Routed d M) (g : F.Good d) : F.Rates (F.rate M) := by
  have pos (i j) : 0 < 2 * (F.w i * F.w j) :=
    mul_pos (by norm_num) (mul_pos (F.pos _) (F.pos _))
  constructor
  · intro i j
    exact div_nonneg (add_nonneg (h.nonneg _ _) (by split; exact le_rfl; exact h.nonneg _ _))
      (pos i j).le
  · intro i j
    rw [rate,rate,mul_comm (F.w j) (F.w i),← add_div,div_le_one (pos i j)]
    exact h.pay_bound _ _
  · intro i j e
    have n := F.edge_ne e
    rw [rate,pay,ite_eq_right n.symm,h.hard e,h.hard (F.symm e),← (g _ _ e).2]
    by_cases k : some i = d i j
    · right
      rw [ite_eq_left k,ite_eq_left k,div_eq_iff (pos i j).ne']
      ring
    · left; simp [k]

lemma Routed.amount_eq (h : F.Routed d M) (g : F.Good d) (i : I) :
    F.amount (F.rate M) i = load M (some i) := by
  have e (j) : 2 * (F.w i * F.w j) * F.rate M i j = pay M i j :=
    mul_div_cancel₀ _ (mul_pos (by norm_num) (mul_pos (F.pos i) (F.pos j))).ne'
  rw [amount,load,Fintype.sum_prod_type]
  simp only [e]
  have f (u v : I) : M (u,v) (some i) =
      (if u = i then M (i,v) (some i) else 0) +
      (if v = i then if u = i then 0 else M (u,i) (some i) else 0) := by
    by_cases a : u = i
    · subst u; simp
    by_cases b : v = i
    · subst v; simp [a]
    simp [a,b,h.zero g (Ne.symm a) (Ne.symm b)]
  calc
    _ = ∑ u, ∑ v,
        ((if u = i then M (i,v) (some i) else 0) +
        (if v = i then if u = i then 0 else M (u,i) (some i) else 0)) := by
      simp only [pay,Finset.sum_add_distrib,← Finset.ite_sum_zero,Finset.sum_ite_eq',
        Finset.mem_univ,ite_true]
    _ = _ := Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => (f u v).symm

end Family
end Tori
end EquivariantThinning
