module

public import TrialSum
public import ArmSystem

@[expose] public section

/-!
# Recovering missing count projections

Leaving one odd row and one even column in addition to the two
singleton cells allows a four-equation closure. The fourth equation
comes from the total mass on even-even pairs.
-/
open Real Set PoissonGroups
noncomputable section
namespace FinitePoissonSplitting
namespace Arms

def eps (n : ℕ) : ℝ := if n % 2 = 0 then 1 else 0

def evenTable (T : Table) : Table := fun i j => T i j * eps i * eps j

def rowDiff (a b : ℝ) (T : Table) (i : ℕ) := (∑' j, T i j) - Q a b i

def trans (T : Table) : Table := fun i j => T j i

variable {a b : ℝ} {T : Table} {m : ℕ}

lemma eps_nonneg (n : ℕ) : 0 ≤ eps n := by unfold eps; split <;> norm_num

lemma eps_sum (i j : ℕ) :
    eps i + eps j = 1 - eps (i+j) + 2*eps i*eps j := by
  unfold eps
  split_ifs <;> first | norm_num1; done | omega

lemma eps_law (a : ℝ) : HasSum (fun n => expTerm a n * eps n) (cosh a) := by
  have h := ((expTerm_hasSum a).add (expTerm_hasSum (-a))).div_const 2
  rw [cosh_eq]
  refine h.congr_fun fun i => ?_
  rw [expTerm,expTerm,neg_pow,eps]
  split
  · next hi =>
    rw [Even.neg_one_pow (Nat.even_iff.mpr hi)]
    ring
  · next hi =>
    rw [Odd.neg_one_pow (Nat.not_even_iff_odd.mp (mt Nat.even_iff.mp hi))]
    ring

lemma size_law (a : ℝ) : HasSum (fun n : ℕ => expTerm a n * n) (a*exp a) := by
  have h : HasSum (fun n : ℕ => expTerm a (n+1) * ((n+1:ℕ):ℝ)) (a*exp a) := by
    refine ((expTerm_hasSum a).mul_left a).congr_fun fun n => ?_
    rw [mul_comm,Nat.cast_add,Nat.cast_one,expTerm_succ]
  simpa using (hasSum_nat_add_iff (f := fun n : ℕ => expTerm a n * n) 1).mp h

lemma total_law (a : ℝ) : HasSum (fun n : ℕ => expTerm a n * 1) (exp a) := by
  simpa using expTerm_hasSum a

structure Partial (a b : ℝ) (T : Table) (m : ℕ) : Prop where
  nonneg : ∀ i j, 0 ≤ T i j
  diag_eq : ∀ n, diag T n = P a b n
  fixed : ∀ i, i ≠ 1 → i ≠ m → HasSum (T i) (Q a b i)
  different : m ≠ 1

namespace Partial

variable (h : Partial a b T m)
include h

lemma row_sum (i : ℕ) : Summable (T i) := by
  have s := (summable_nat_add_iff i).mpr (expTerm_summable (a+b))
  refine Summable.of_nonneg_of_le (h.nonneg i) ?_ s
  intro j
  change T i j ≤ P a b (j+i)
  rw [← h.diag_eq,diag]
  have e := Finset.single_le_sum (f := fun k => T k (j+i-k))
    (s := Finset.range (j+i+1)) (fun k _ => h.nonneg _ _)
    (Finset.mem_range.mpr (by omega : i < j+i+1))
  rw [Nat.add_sub_cancel] at e
  exact e

lemma weighted {f : ℕ → ℝ} {A : ℝ} (hf : ∀ i, 0 ≤ f i)
    (hs : HasSum (fun i => expTerm a i * f i) A) :
    HasSum (diag (fun i j => T i j * f i))
      (exp b * A + rowDiff a b T 1 * f 1 + rowDiff a b T m * f m) := by
  have e : HasSum (fun i => (∑' j, T i j) * f i)
      (exp b * A + rowDiff a b T 1 * f 1 + rowDiff a b T m * f m) := by
    refine (((hs.mul_left (exp b)).add (hasSum_ite_eq (1:ℕ) (rowDiff a b T 1 * f 1))).add
      (hasSum_ite_eq m (rowDiff a b T m * f m))).congr_fun fun i => ?_
    by_cases hi : i = 1
    · subst i
      rw [ite_eq_left rfl,ite_eq_right h.different.symm,rowDiff,Q]
      ring
    by_cases e : i = m
    · subst i
      rw [ite_eq_right hi,ite_eq_left rfl,rowDiff,Q]
      ring
    rw [ite_eq_right hi,ite_eq_right e,(h.fixed i hi e).tsum_eq,Q]
    ring
  have s : Summable (fun z : ℕ × ℕ => T z.1 z.2 * f z.1) := by
    refine (summable_prod_of_nonneg (fun z => mul_nonneg (h.nonneg _ _) (hf _))).mpr
      ⟨fun i => (h.row_sum i).mul_right (f i),?_⟩
    simpa only [tsum_mul_right] using e.summable
  have t := diag_sum (T := fun i j => T i j * f i) s
  rw [s.tsum_prod] at t
  simpa only [tsum_mul_right,e.tsum_eq] using t

lemma diffs : rowDiff a b T 1 + rowDiff a b T m = 0 := by
  have e := h.weighted (fun _ => zero_le_one) (total_law a)
  have s : HasSum (diag (fun i j => T i j * 1)) (exp (a+b)) := by
    simp only [mul_one]
    exact (expTerm_hasSum _).congr_fun h.diag_eq
  have t := e.unique s
  rw [exp_add] at t
  linarith

lemma full (hm : rowDiff a b T m = 0) (i : ℕ) : HasSum (T i) (Q a b i) := by
  have eq : rowDiff a b T i = 0 := by
    by_cases x : i = 1
    · subst i
      linarith [h.diffs]
    by_cases y : i = m
    · subst i
      exact hm
    exact sub_eq_zero.mpr (h.fixed i x y).tsum_eq
  rw [← sub_eq_zero.mp eq]
  exact (h.row_sum _).hasSum

end Partial

lemma joint_moment {f : ℕ → ℝ} {A B : ℝ}
    (h : HasSum (diag (fun i j => T i j * f i)) A)
    (k : HasSum (diag (fun i j => trans T i j * f i)) B) :
    HasSum (diag (fun i j => T i j * (f i+f j))) (A+B) := by
  refine (h.add k).congr_fun fun n => ?_
  have e := diag_flip (fun i j => T i j * f j) n
  change diag _ n = diag _ n + diag (fun i j => T j i * f i) n
  rw [e,← diag_add]
  simp only [mul_add]

lemma joint_size (a b : ℝ) (d : ∀ n, diag T n = P a b n) :
    HasSum (diag (fun i j => T i j * ((i:ℝ)+j))) ((a+b)*exp (a+b)) := by
  refine (size_law _).congr_fun fun n => ?_
  change diag _ _ = P a b n * n
  rw [← d,diag,diag,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h := Finset.mem_range.mp hi
  rw [← Nat.cast_add,Nat.add_sub_of_le (by omega)]

lemma joint_eps (a b : ℝ) (d : ∀ n, diag T n = P a b n)
    (e : HasSum (diag (evenTable T)) (cosh a*cosh b)) :
    HasSum (diag (fun i j => T i j * (eps i+eps j)))
      (exp b * cosh a + exp a * cosh b) := by
  have r := (((expTerm_hasSum (a+b)).sub (eps_law (a+b))).add (e.mul_left 2))
  have w : exp (a+b) - cosh (a+b) + 2*(cosh a*cosh b) =
      exp b * cosh a + exp a * cosh b := by
    rw [cosh_eq,cosh_eq,cosh_eq,neg_add,exp_add,exp_add]
    ring
  rw [w] at r
  refine r.congr_fun fun n => ?_
  change diag _ n = P a b n - P a b n * eps n + 2 * diag (evenTable T) n
  rw [← d,diag,diag,diag,Finset.sum_mul,← Finset.sum_sub_distrib,
    Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h := Finset.mem_range.mp hi
  rw [eps_sum,Nat.add_sub_of_le (by omega),evenTable]
  ring

theorem four_closure (ha : 0 < a) (hb : 0 < b)
    (l : Partial a b T 3) (r : Partial b a (trans T) 2)
    (e : HasSum (diag (evenTable T)) (cosh a*cosh b)) :
    Trial.Margins a b T := by
  have v := joint_moment (l.weighted eps_nonneg (eps_law a))
    (r.weighted eps_nonneg (eps_law b))
  have y := v.unique (joint_eps _ _ l.diag_eq e)
  norm_num [eps] at y
  have w := joint_moment (l.weighted (fun _ => Nat.cast_nonneg _) (size_law a))
    (r.weighted (fun _ => Nat.cast_nonneg _) (size_law b))
  have z := w.unique (joint_size _ _ l.diag_eq)
  norm_num [exp_add] at z
  have u : rowDiff b a (trans T) 2 = 0 := by linarith
  have t : rowDiff a b T 3 = 0 := by linarith [l.diffs,r.diffs]
  exact ⟨ha,hb,l.nonneg,l.full t,r.full u⟩

end Arms
end FinitePoissonSplitting
