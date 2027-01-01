module

public import TailMoves
public import Mathlib.Order.FixedPoints

@[expose] public section

/-!
# A fixed point for three cells on each large antidiagonal

Two cells supply the high row and column directly. The third cell
has both coordinates at least two and may supply a lower index.
-/
open Real Set PoissonGroups
noncomputable section
namespace FinitePoissonSplitting
namespace Arms

def P (a b : ℝ) := expTerm (a+b)
def Q (a b : ℝ) (i : ℕ) := exp b * expTerm a i

structure Layout where
  cut : ℕ
  h : ℕ → ℕ
  g : ℕ → ℕ
  low : 2 ≤ cut
  left : ∀ n, cut < n → 2 ≤ h n
  right : ∀ n, cut < n → 2 ≤ g n
  counts : ∀ n, cut < n → h n + g n = n

def Layout.swap (L : Layout) : Layout :=
  ⟨L.cut,L.g,L.h,L.low,L.right,L.left,
    fun n hn => (Nat.add_comm _ _).trans (L.counts n hn)⟩

def part (k : ℕ) (f : ℕ → ℕ) (i : ℕ) (z : ℕ → ℝ) (n : ℕ) :=
  if k < n ∧ f n = i then z n else 0

def spread (k : ℕ) (f : ℕ → ℕ) (i : ℕ) (z : ℕ → ℝ) :=
  ∑' n, part k f i z n

variable {a b : ℝ} {k i n : ℕ} {f : ℕ → ℕ} {L : Layout} {z w : ℕ → ℝ}

lemma part_nonneg (p : ∀ n, 0 ≤ z n) (n : ℕ) : 0 ≤ part k f i z n := by
  unfold part
  split
  · exact p _
  · exact le_rfl

lemma part_le (p : ∀ n, 0 ≤ z n) (n : ℕ) : part k f i z n ≤ z n := by
  unfold part
  split
  · exact le_rfl
  · exact p _

lemma part_sum (p : ∀ n, 0 ≤ z n) (s : Summable z) :
    HasSum (part k f i z) (spread k f i z) :=
  (Summable.of_nonneg_of_le (part_nonneg p) (part_le p) s).hasSum

lemma spread_nonneg (p : ∀ n, 0 ≤ z n) : 0 ≤ spread k f i z :=
  tsum_nonneg (part_nonneg p)

lemma spread_mono (p : ∀ n, 0 ≤ z n) (s : Summable w) (e : ∀ n, z n ≤ w n) :
    spread k f i z ≤ spread k f i w := by
  have r := Summable.of_nonneg_of_le p e s
  refine (part_sum (k := k) (f := f) (i := i) p r).summable.tsum_le_tsum ?_
    (part_sum (fun n => (p n).trans (e n)) s).summable
  intro n
  unfold part
  split
  · exact e _
  · exact le_rfl

lemma spread_bound (p : ∀ n, 0 ≤ z n) (s : Summable (expTerm a))
    (e : ∀ n, z n ≤ expTerm a n) {r : ℕ}
    (l : ∀ n, k < n → f n = i → r ≤ n) : spread k f i z ≤ expTail a r := by
  have q := part_sum (k := k) (f := f) (i := i) p (Summable.of_nonneg_of_le p e s)
  have d : (∑ n ∈ Finset.range r, part k f i z n) = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    exact ite_eq_right fun h => (Finset.mem_range.mp hn).not_ge (l n h.1 h.2)
  have u : HasSum (fun n => part k f i z (n+r)) (spread k f i z) := by
    rw [hasSum_nat_add_iff,d,add_zero]
    exact q
  rw [← u.tsum_eq]
  exact u.summable.tsum_le_tsum (fun _ => (part_le p _).trans (e _)) ((summable_nat_add_iff r).mpr s)

structure Room (a b : ℝ) (L : Layout) : Prop where
  apos : 0 < a
  bpos : 0 < b
  ends : ∀ i, L.cut ≤ i → Q a b i + Q b a i ≤ P a b (i+1)
  left : ∀ i, L.cut ≤ i → spread L.cut L.h i (P a b) ≤ Q a b i
  right : ∀ i, L.cut ≤ i → spread L.cut L.g i (P a b) ≤ Q b a i

def arm (L : Layout) (a b : ℝ) (z : ℕ → ℝ) (i : ℕ) :=
  Q a b i - spread L.cut L.h i z

structure Plan (a b : ℝ) (L : Layout) where
  z : ℕ → ℝ
  nonneg : ∀ n, 0 ≤ z n
  bound : ∀ n, z n ≤ P a b n
  below : ∀ n, n ≤ L.cut → z n = 0
  axisL : ∀ i, L.cut ≤ i → 0 ≤ arm L a b z i
  axisR : ∀ i, L.cut ≤ i → 0 ≤ arm L.swap b a z i
  conserve : ∀ i, L.cut ≤ i →
    z (i+1) + arm L a b z i + arm L.swap b a z i = P a b (i+1)

abbrev Box (a b : ℝ) := ∀ n, Set.Icc (0:ℝ) (P a b n)

def values (x : Box a b) (i : ℕ) : ℝ := (x i).val

lemma values_nonneg (x : Box a b) (i : ℕ) : 0 ≤ values x i := (x i).property.1

lemma values_le (x : Box a b) (i : ℕ) : values x i ≤ P a b i := (x i).property.2

lemma values_sum (x : Box a b) : Summable (values x) :=
  Summable.of_nonneg_of_le (values_nonneg x) (values_le x) (expTerm_summable _)

namespace Room

variable (h : Room a b L)

lemma armL (h : Room a b L) (x : Box a b) (hi : L.cut ≤ i) :
    0 ≤ arm L a b (values x) i :=
  sub_nonneg.mpr ((spread_mono (values_nonneg x) (expTerm_summable _) (values_le x)).trans
    (h.left i hi))

lemma armR (h : Room a b L) (x : Box a b) (hi : L.cut ≤ i) :
    0 ≤ arm L.swap b a (values x) i :=
  sub_nonneg.mpr ((spread_mono (values_nonneg x) (expTerm_summable _) (values_le x)).trans
    (h.right i hi))

def update (h : Room a b L) (x : Box a b) : Box a b :=
  fun n => if e : L.cut < n then
    ⟨P a b n - arm L a b (values x) (n-1) - arm L.swap b a (values x) (n-1),by
      have t : L.cut ≤ n-1 := by omega
      refine ⟨?_,by linarith [h.armL x t,h.armR x t]⟩
      have q := h.ends _ t
      rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at q
      unfold arm
      linarith [spread_nonneg (k := L.cut) (f := L.h) (i := n-1) (values_nonneg x),
        spread_nonneg (k := L.swap.cut) (f := L.swap.h) (i := n-1) (values_nonneg x)]⟩
    else ⟨0,le_rfl,(expTerm_pos (add_pos h.apos h.bpos) n).le⟩
 
def step (h : Room a b L) : Box a b →o Box a b where
  toFun := h.update
  monotone' x y e n := by
    dsimp only [update]
    split
    · change P a b n - arm L a b (values x) (n-1) - arm L.swap b a (values x) (n-1) ≤
        P a b n - arm L a b (values y) (n-1) - arm L.swap b a (values y) (n-1)
      have u : ∀ i, values x i ≤ values y i := fun i => e i
      unfold arm
      linarith [spread_mono (k := L.cut) (f := L.h) (i := n-1) (values_nonneg x) (values_sum y) u,
        spread_mono (k := L.swap.cut) (f := L.swap.h) (i := n-1) (values_nonneg x) (values_sum y) u]
    · exact le_rfl

def plan (h : Room a b L) : Plan a b L := by
  have : ∀ n, Fact ((0:ℝ) ≤ P a b n) := fun n => ⟨(expTerm_pos (add_pos h.apos h.bpos) n).le⟩
  let y := OrderHom.lfp h.step
  have eq : h.update y = y := h.step.map_lfp
  refine ⟨values y,values_nonneg y,values_le y,?_,fun _ hi => h.armL y hi,
    fun _ hi => h.armR y hi,?_⟩
  · intro n hn
    have t := congrArg (fun x : Box a b => values x n) eq
    simp only [values,update,dite_eq_right (not_lt.mpr hn)] at t
    exact t.symm
  · intro i hi
    have t := congrArg (fun x : Box a b => values x (i+1)) eq
    have r : L.cut < i+1 := by omega
    simp only [values,update,dite_eq_left r,Nat.add_sub_cancel] at t
    unfold values at t ⊢
    linarith

end Room

end Arms
end FinitePoissonSplitting
