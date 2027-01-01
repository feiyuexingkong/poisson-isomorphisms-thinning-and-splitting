module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Transport of arbitrary count laws

Set aside every nonexcess input row on the diagonal. Match the remaining
masses by common quantiles. Instead of splitting row two in advance we
show that its overlap with column one has the required upper bound.
-/
open Filter Topology
noncomputable section
namespace EquivariantThinning
namespace Counts

abbrev Seq := ℕ → ℝ

structure Law (p : Seq) : Prop where
  nonneg : ∀ n, 0 ≤ p n
  total : HasSum p 1

def before (p : Seq) (k : ℕ) := ∑ i ∈ Finset.range k, p i

@[simp] lemma before_zero (p : Seq) : before p 0 = 0 := by simp [before]

lemma before_succ (p : Seq) (k : ℕ) :
    before p (k+1) = before p k + p k := Finset.sum_range_succ _ _

def excess (p q : Seq) (n : ℕ) : ℝ := if q n < p n then p n else 0

/-- The two inequalities of Theorem 2.1, with the prefix ending just before
the given index. -/
structure Criterion (p q : Seq) (τ : ℝ) : Prop where
  counts : ∀ j : ℕ, 1 ≤ j → before p (j+1) + excess p q (j+1) ≤ before q (j+1)
  empty : p 0 + excess p q 1 + τ * excess p q 2 ≤ q 0

/-- The transport is a joint law, including the fixed diagonal. -/
structure Plan (p q : Seq) (τ : ℝ) (M : ℕ → Seq) : Prop where
  nonneg : ∀ n k, 0 ≤ M n k
  row : ∀ n, HasSum (M n) (p n)
  col : ∀ k, HasSum (fun n => M n k) (q k)
  fixed : ∀ n, p n ≤ q n → ∀ k, M n k = if k = n then p n else 0
  drop : ∀ n, q n < p n → ∀ k, n ≤ k → M n k = 0
  pair : q 2 < p 2 → M 2 1 ≤ (1 - τ) * p 2

variable {p q : Seq} {τ : ℝ}

lemma before_nonneg (hp : ∀ i, 0 ≤ p i) (n : ℕ) : 0 ≤ before p n :=
  Finset.sum_nonneg fun i _ => hp i

lemma before_mono (hp : ∀ i, 0 ≤ p i) : Monotone (before p) :=
  monotone_nat_of_le_succ fun i => by rw [before_succ]; exact le_add_of_nonneg_right (hp i)

lemma before_bound {a : ℝ} (hp : ∀ i, 0 ≤ p i) (s : HasSum p a) (n : ℕ) :
    before p n ≤ a :=
  (s.summable.sum_le_tsum _ (fun i _ => hp i)).trans_eq s.tsum_eq

def fixed (p q : Seq) (n : ℕ) := p n - excess p q n
def demand (p q : Seq) (n : ℕ) := q n - fixed p q n

lemma excess_nonneg (hp : Law p) (q : Seq) (n : ℕ) : 0 ≤ excess p q n := by
  unfold excess
  split
  · exact hp.nonneg _
  · exact le_rfl

lemma demand_nonneg (hq : Law q) (p : Seq) (n : ℕ) : 0 ≤ demand p q n := by
  unfold demand fixed excess
  split
  · simpa using hq.nonneg n
  · simp_all

lemma fixed_sum (hp : Law p) (q : Seq) : Summable (fixed p q) := by
  apply Summable.of_nonneg_of_le _ _ hp.total.summable
  · intro n
    unfold fixed excess
    split <;> simp [hp.nonneg]
  · intro n
    exact sub_le_self _ (excess_nonneg hp q _)

lemma before_demand (p q : Seq) (n : ℕ) :
    before (demand p q) n = before q n - before p n + before (excess p q) n := by
  unfold before demand fixed
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib]
  ring

lemma Criterion.zero_le (hp : Law p) (h : Criterion p q τ) (hτ : 0 ≤ τ) :
    p 0 ≤ q 0 := by
  linarith [h.empty,excess_nonneg hp q 1,mul_nonneg hτ (excess_nonneg hp q 2)]

lemma Criterion.prefix (hp : Law p) (h : Criterion p q τ) (hτ : 0 ≤ τ) (n : ℕ) :
    before (excess p q) (n+1) ≤ before (demand p q) n := by
  rw [before_succ,before_demand]
  suffices before p n + excess p q n ≤ before q n by linarith
  cases n with
  | zero => simp [excess,not_lt.mpr (h.zero_le hp hτ)]
  | succ j =>
    by_cases hj : 1 ≤ j
    · exact h.counts j hj
    have : j = 0 := by omega
    subst j
    simp only [before_succ,before_zero,zero_add]
    linarith [h.empty,mul_nonneg hτ (excess_nonneg hp q 2)]

/-- Length of input interval `n` consumed by a prefix of mass `t`. -/
def used (a : Seq) (n : ℕ) (t : ℝ) :=
  min (before a (n+1)) t - min (before a n) t

def overlap (a b : Seq) (n k : ℕ) :=
  used a n (before b (k+1)) - used a n (before b k)

lemma used_nonneg (hp : ∀ n, 0 ≤ p n) (n : ℕ) (x : ℝ) :
    0 ≤ used p n x :=
  sub_nonneg.mpr (min_le_min (before_mono hp (Nat.le_succ n)) le_rfl)

lemma used_mono (hp : ∀ n, 0 ≤ p n) (n : ℕ) : Monotone (used p n) := by
  intro x y h
  unfold used
  rcases le_total y (before p n) with l|l
  · rw [min_eq_right l,min_eq_right (h.trans l),min_eq_right
      (show x ≤ before p (n+1) from (h.trans l).trans (before_mono hp (Nat.le_succ _))),
      min_eq_right (l.trans (before_mono hp (Nat.le_succ _)))]
    simp
  rcases le_total x (before p n) with r|r
  · rw [min_eq_right r,min_eq_right (r.trans (before_mono hp (Nat.le_succ _))),sub_self]
    exact used_nonneg hp n y
  · rw [min_eq_left r,min_eq_left l]
    exact sub_le_sub (min_le_min le_rfl h) le_rfl

lemma overlap_nonneg (hp : ∀ n, 0 ≤ p n) (hq : ∀ n, 0 ≤ q n) (n k : ℕ) :
    0 ≤ overlap p q n k :=
  sub_nonneg.mpr (used_mono hp _ (before_mono hq (Nat.le_succ k)))

lemma overlap_symm (p q : Seq) (n k : ℕ) : overlap p q n k = overlap q p k n := by
  unfold overlap used
  simp only [min_comm (before q _)]
  ring

lemma overlap_sum {t : ℝ} (hp : ∀ n, 0 ≤ p n) (hq : ∀ n, 0 ≤ q n)
    (sp : HasSum p t) (sq : HasSum q t) (n : ℕ) :
    HasSum (overlap p q n) (p n) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (overlap_nonneg hp hq n) _).mpr
  have eq (k : ℕ) : ∑ i ∈ Finset.range k, overlap p q n i = used p n (before q k) := by
    rw [show (fun i => overlap p q n i) =
      (fun i => used p n (before q (i+1)) - used p n (before q i)) from rfl]
    rw [Finset.sum_range_sub (fun i => used p n (before q i))]
    simp [used,min_eq_right (before_nonneg hp n),min_eq_right (before_nonneg hp (n+1))]
  simp only [eq]
  have hq' : Tendsto (before q) atTop (𝓝 t) := sq.tendsto_sum_nat
  have lim := ((tendsto_const_nhds (x := before p (n+1))).min hq').sub
    ((tendsto_const_nhds (x := before p n)).min hq')
  rw [min_eq_left (before_bound hp sp _),min_eq_left (before_bound hp sp _),
    show before p (n+1) - before p n = p n by rw [before_succ,add_sub_cancel_left]] at lim
  exact lim

lemma overlap_zero (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    {n k : ℕ} (h : before p (n+1) ≤ before q k) :
    overlap p q n k = 0 := by
  have a := (before_mono hp (Nat.le_succ n)).trans h
  have b := before_mono hq (Nat.le_succ k)
  unfold overlap used
  rw [min_eq_left (h.trans b),min_eq_left (a.trans b),min_eq_left h,min_eq_left a,sub_self]

def quantile (p q : Seq) (n k : ℕ) :=
  overlap (excess p q) (demand p q) n k + if k = n then fixed p q n else 0

lemma quantile_fixed {n : ℕ} (h : p n ≤ q n) (k : ℕ) :
    quantile p q n k = if k = n then p n else 0 := by
  simp [quantile,overlap,used,before_succ (excess p q) n,fixed,excess,not_lt.mpr h]

lemma quantile_pair (hp : Law p) (h : Criterion p q τ) (hτ : 0 ≤ τ) (hτ' : τ ≤ 1)
    (e : q 2 < p 2) : quantile p q 2 1 ≤ (1-τ) * p 2 := by
  let a := excess p q
  let b := demand p q
  have x : a 2 = p 2 := by simp [a,excess,e]
  have l : before a 2 + τ * p 2 ≤ before b 1 := by
    dsimp only [a,b]
    rw [before_demand,before_succ (excess p q) 1]
    have le := h.empty
    rw [show excess p q 2 = p 2 from x] at le
    simp only [before_succ,before_zero,zero_add]
    linarith
  have r : before a 2 + τ * p 2 ≤ before a 3 := by
    rw [before_succ _ 2,x]
    linarith [mul_le_mul_of_nonneg_right hτ' (hp.nonneg 2)]
  have z : before a 2 ≤ before b 1 :=
    le_trans (le_add_of_nonneg_right (mul_nonneg hτ (hp.nonneg _))) l
  have u : before a 3 ≤ before b 2 := h.prefix hp hτ 2
  have v : before a 2 ≤ before b 2 :=
    le_trans (before_mono (excess_nonneg hp q) (by decide : 2 ≤ 3)) u
  change used a 2 (before b 2) - used a 2 (before b 1) +
    (if (1:ℕ) = 2 then fixed p q 2 else 0) ≤ _
  rw [ite_eq_right (by decide : (1:ℕ) ≠ 2),add_zero,used,used,
    min_eq_left u,min_eq_left v,min_eq_left z]
  linarith [le_min r l,before_succ a 2]

theorem quantile_plan (hp : Law p) (hq : Law q) (h : Criterion p q τ)
    (hτ : 0 ≤ τ) (hτ' : τ ≤ 1) : Plan p q τ (quantile p q) := by
  let s := ∑' n, fixed p q n
  have hs : HasSum (fixed p q) s := (fixed_sum hp q).hasSum
  have sa : HasSum (excess p q) (1 - s) := by
    simpa [fixed] using hp.total.sub hs
  have sb : HasSum (demand p q) (1 - s) := hq.total.sub hs
  have ha := excess_nonneg hp q
  have hb := demand_nonneg hq p
  refine ⟨?_,?_,?_,fun _ hn => quantile_fixed hn,?_,quantile_pair hp h hτ hτ'⟩
  · intro n k
    unfold quantile
    apply add_nonneg (overlap_nonneg ha hb _ _)
    split
    · unfold fixed excess
      split <;> simp [hp.nonneg]
    · exact le_rfl
  · intro n
    have hrow := (overlap_sum ha hb sa sb n).add (hasSum_ite_eq n (fixed p q n))
    rw [show excess p q n + fixed p q n = p n by unfold fixed; ring] at hrow
    exact hrow
  · intro k
    have hcol := (overlap_sum hb ha sb sa k).add (hasSum_ite_eq k (fixed p q k))
    rw [show demand p q k + fixed p q k = q k by unfold demand; ring] at hcol
    have f : (fun n => quantile p q n k) =
        (fun n => overlap (demand p q) (excess p q) k n + if n = k then fixed p q k else 0) := by
      funext n
      rw [quantile,overlap_symm]
      by_cases hn : n = k
      · subst n
        rfl
      · simp [hn,Ne.symm hn]
    rw [f]
    exact hcol
  · intro n e k hnk
    rw [quantile,overlap_zero ha hb ((h.prefix hp hτ n).trans (before_mono hb hnk))]
    simp [fixed,excess,e]

end Counts
end EquivariantThinning
