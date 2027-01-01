module

public import LowerTable
public import PairTrial

@[expose] public section

/-! # Extending the three finite capacity checks to every high input -/
open Real MeasureTheory PoissonGroups
noncomputable section
namespace FinitePoissonSplitting
namespace Lower
open Trial

def usePair (a b : ℝ) (n : ℕ) :=
  if n = 5 then m23 a b else if n = 6 then m24 a b
  else if 7 ≤ n then x a * expTerm b (n-2) - expTerm b (n-2+1) else 0

def rate (a b s h : ℝ) (n : ℕ) := usePair a b n * (s/h)
def rateA (a b : ℝ) := rate a b (priceA a b) (highA a b)
def rateB (a b : ℝ) := rate b a (priceB a b) (highB a b)

variable {a b s H : ℝ} {n : ℕ}

lemma use_formula (a b : ℝ) (hn : 4 ≤ n) :
    table a b 2 (n-2) = usePair a b n ∧ table a b (n-2) 2 = usePair b a n := by
  by_cases r : n ≤ 6
  · rw [small a b (by decide) (by omega),small a b (by omega) (by decide)]
    interval_cases n <;> exact ⟨rfl,rfl⟩
  rw [largeR a b _ (by omega),largeL a b (by omega),
    (adjust_hi a (i := n-2) (by omega)).2.2,(adjust_hi b (i := n-2) (by omega)).2.2,
    x_eq,x_eq,mul_comm (expTerm b _),mul_comm (expTerm a _)]
  simp only [usePair,ite_eq_right (show n ≠ 5 by omega),ite_eq_right (show n ≠ 6 by omega),
    ite_eq_left (show 7 ≤ n by omega),sub_eq_add_neg]
  constructor <;> trivial

lemma tail_room (ha : 4/3 < a) (hb : 0 < b) (ub : b < 2)
    (hs : 0 < s) (_hh : 0 < H) (r : Budget a b s H) {i : ℕ} (hi : 5 ≤ i) :
    s * (x a * expTerm b i) < H * expTerm (a+b) (i+2) := by
  have p : 0 < a := by linarith
  induction i, hi using Nat.le_induction with
  | base => exact r.2.2
  | succ i hi ih =>
    have l : (5:ℝ) ≤ i := by exact_mod_cast hi
    have u := expTerm_succ b i
    have v := expTerm_succ (a+b) (i+2)
    push_cast at v
    have o : 0 < x a := by unfold x; positivity
    have m : ((i:ℝ)+3) * expTerm b (i+1) ≤ (a+b) * expTerm b i := by
      have t := mul_le_mul_of_nonneg_right (show (i:ℝ)+3 ≤ 3/2*(i+1) by linarith)
        (expTerm_pos hb (i+1)).le
      linarith [mul_le_mul_of_nonneg_right (show 3/2*b ≤ a+b by linarith) (expTerm_pos hb i).le]
    rw [show i+1+2 = i+2+1 by omega]
    apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℝ) ≤ i+3)
    linarith [mul_lt_mul_of_pos_left ih (add_pos p hb),
      mul_le_mul_of_nonneg_left m (mul_pos hs o).le, congrArg (H * ·) v]

lemma rate_room (ha : 4/3 < a) (hb : 0 < b) (ub : b < 2)
    (hs : 0 < s) (hh : 0 < H) (r : Budget a b s H) (hn : 4 ≤ n) :
    rate a b s H n < expTerm (a+b) n := by
  have p : 0 < a := by linarith
  rw [rate,mul_comm,div_mul_eq_mul_div,div_lt_iff₀ hh,mul_comm _ H]
  by_cases r₀ : n ≤ 6
  · interval_cases n
    · exact (mul_zero s).trans_lt (mul_pos hh (expTerm_pos (add_pos p hb) _))
    · exact r.1
    · exact r.2.1
  rw [usePair,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega)]
  have t := tail_room ha hb ub hs hh r (show 5 ≤ n-2 by omega)
  rw [Nat.sub_add_cancel (by omega : 2 ≤ n)] at t
  linarith [mul_pos hs (expTerm_pos hb (n-2+1))]

def slots (a b : ℝ) (n : ℕ) (k : Slot n) := table a b k.val (n-k.val)

lemma left_slot (a b : ℝ) (n : ℕ) : slots a b n (initial n).all = table a b n 0 := by
  have h : (initial n).all.val = n := (initial n).all_size
  rw [slots,h,Nat.sub_self]

lemma right_slot (a b : ℝ) (n : ℕ) : slots a b n (terminal n).all = table a b 0 n := by
  have h : (terminal n).all.val = 0 := (initial_terminal n).swap.all_zero
  rw [slots,h,Nat.sub_zero]

namespace Range
variable (h : Range a b)
include h

lemma mass (n : ℕ) : ConstantMass (expTerm (a+b) n) (slots a b n) where
  pos := expTerm_pos (add_pos h.apos h.bpos) _
  nonneg _ := h.nonneg _ _
  total := ((initial_terminal n).fold (table a b)).trans (diagonal _ _ _)

lemma shared (hn : 4 ≤ n) :
    Shared (expTerm (a+b) n) (rateA a b n) (rateB a b n) (probB a b) (slots a b n) := by
  obtain ⟨e,f⟩ := use_formula a b hn
  have a₀ : 0 ≤ usePair a b n := e ▸ h.nonneg 2 (n-2)
  have b₀ : 0 ≤ usePair b a n := f ▸ h.nonneg (n-2) 2
  refine ⟨hn,⟨h.beta_pos,h.beta_lt⟩,
    ⟨mul_nonneg a₀ (div_pos h.price_pos h.la).le,rate_room h.al h.bpos h.bu h.price_pos h.la h.ca hn⟩,
    ⟨mul_nonneg b₀ (div_pos h.pr h.lb).le,?_⟩,h.mass n,?_,?_,?_,?_⟩
  · rw [add_comm]
    exact rate_room h.bl h.apos h.au h.pr h.lb h.cb hn
  · rw [left_slot,right_slot]
    exact axes a b (by omega)
  · intro k hk
    rw [slots,hk,e,rateA,rate,mul_assoc,div_mul_eq_mul_div,mul_comm (priceA a b),
      h.price_eq,div_self h.la.ne',mul_one]
  · intro k hk
    rw [slots,hk,show n-(n-2) = 2 by omega,f,rateB,rate,mul_assoc,
      div_mul_eq_mul_div,mul_comm (priceB a b),h.priceB_eq]
    exact mul_le_of_le_one_right b₀ ((div_le_one h.lb).mpr (sub_le_self _ h.plain_nonneg))
  · intro u
    subst n
    norm_num [rateA,rate,usePair]

omit h in
lemma rate_sum {m : ℕ → ℝ} {q t u : ℝ} (hm : HasSum m q)
    (c₀ : m 0 = u) (c₁ : m 1 = t) (ch : H = q-u-t) (hh : 0 < H)
    (e : ∀ n, 4 ≤ n → m (n-2) = usePair a b n) (s : ℝ) :
    HasSum (rate a b s H) s := by
  have r : HasSum (fun i => m (i+2)) H := by
    rw [hasSum_nat_add_iff,Finset.sum_range_succ,Finset.sum_range_one,c₀,c₁,show H+(u+t)=q by linarith]
    exact hm
  have g := r.mul_right (s/H)
  rw [mul_div_cancel₀ _ hh.ne'] at g
  have x : HasSum (fun i => rate a b s H (i+4)) s := by
    refine g.congr_fun fun i => ?_
    rw [rate,← e _ (by omega),show i+4-2=i+2 by omega]
  rw [hasSum_nat_add_iff] at x
  have z : (∑ i ∈ Finset.range 4, rate a b s H i) = 0 := by
    norm_num [Finset.sum_range_succ,rate,usePair]
  rwa [z,add_zero] at x

lemma rateA_sum : HasSum (rateA a b) (priceA a b) := by
  have t := h.row 2
  rw [x_eq] at t
  refine rate_sum t ?_ ?_ (show highA a b = exp b*x a - u a b - m21 a b from rfl)
    h.la (fun _ e => (use_formula a b e).1) _
  · exact small a b (by decide) (by decide)
  · exact small a b (by decide) (by decide)

lemma rateB_sum : HasSum (rateB a b) (priceB a b) := by
  have t := h.col 2
  rw [x_eq] at t
  refine rate_sum t ?_ ?_ (show highB a b = exp a*x b - v b - m12 a b from rfl)
    h.lb (fun _ e => (use_formula a b e).2) _
  · exact small a b (by decide) (by decide)
  · exact small a b (by decide) (by decide)

end Range
end Lower
end FinitePoissonSplitting
