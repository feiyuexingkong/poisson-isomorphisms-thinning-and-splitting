module

public import Ticket

@[expose] public section

/-! # Combining the success and failure branches on one antidiagonal -/
open MeasureTheory Set Filter Function IIDCloud PoissonGroups EquivariantThinning.Cube
open UniversalPoisson.Codes
noncomputable section
namespace FinitePoissonSplitting
namespace Roles


open Trial

variable {n m : ℕ} {L R : Side n} {P : ℝ} {t : Slot n → ℝ}

structure Book (L R : Side n) where
  window : Slot n → Window
  amount : Slot n → ℝ
  price : Slot n → ℝ
  nonneg : ∀ i, 0 ≤ amount i
  priceHigh : ∀ i, amount i ≤ price i
  priceZero : ∀ i, ¬Proper i → price i = 0
  ticket : ∀ i, Ticket (L.port i) (R.port i) (window i) (amount i) (price i)

namespace Book
variable (A : Book L R)

def returns (j : Slot n) (z : Tuple Seed n) :=
  ∑ i, (A.ticket i).lose j z

lemma clean_returns (j : Slot n) : Clean (A.returns j) :=
  Clean.sum _ fun i _ => (A.ticket i).losses j

lemma receipts (j : Slot n) {z : Tuple Seed n} (hz : Injective (tags z)) :
    (∑ i, ∑ π : Perm n, (A.ticket i).win (perm π z)) +
      (∑ π : Perm n, A.returns j (perm π z)) = num n * ∑ i, A.price i := by
  unfold returns
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Perm n))),
    ← Finset.sum_add_distrib,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => (A.ticket i).balance j z hz

lemma win_empty {i : Slot n} (hi : ¬Proper i) {z : Tuple Seed n} (hz : Injective (tags z)) :
    (A.ticket i).win z = 0 := by
  have e := (A.ticket i).balance i z hz
  have eu := e.trans ((congrArg (num n * ·) (A.priceZero i hi)).trans (mul_zero _))
  have b := Finset.single_le_sum (s := Finset.univ)
    (f := fun π : Perm n => (A.ticket i).win (perm π z))
    (fun _ _ => (A.ticket i).wins.nonneg _) (Finset.mem_univ (1 : Perm n))
  have l : 0 ≤ ∑ π : Perm n, (A.ticket i).lose i (perm π z) :=
    Finset.sum_nonneg fun _ _ => ((A.ticket i).losses i).nonneg _
  change (A.ticket i).win z ≤ _ at b
  exact le_antisymm (by linarith) ((A.ticket i).wins.nonneg _)

lemma returns_law (j : Slot n) {e : Port m n}
    (h : ∀ i, LossLaw ((A.ticket i).lose j) e (A.price i - A.amount i)) :
    LossLaw (A.returns j) e ((∑ i, A.price i) - ∑ i, A.amount i) := by
  intro f hf
  refine (A.clean_returns j).integral hf ?_
  simp only [returns,Finset.sum_mul]
  have it (i) (_ : i ∈ Finset.univ) :
      Integrable (fun z => (A.ticket i).lose j z * f (z ∘ e)) (iid bank n) :=
    (h i f hf).integrable
  rw [integral_finsetSum _ it]
  rw [← Finset.sum_sub_distrib,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => (h i f hf).value

end Book

structure Ledger (P : ℝ) (t : Slot n → ℝ) (A : Book L R) (B : Book R L) : Prop where
  total : ∑ i, t i = P
  empty : ∀ i, ¬Proper i → t i = 0
  cell : ∀ i, A.amount i + B.amount i ≤ t i
  costs : (∑ i, A.price i) + (∑ i, B.price i) ≤ P

namespace Ledger

variable {A : Book L R} {B : Book R L} (C : Ledger P t A B)

def space (P : ℝ) (A : Book L R) (B : Book R L) :=
  P - ((∑ i, A.amount i) + ∑ i, B.amount i)

def slack (P : ℝ) (A : Book L R) (B : Book R L) :=
  P - ((∑ i, A.price i) + ∑ i, B.price i)

def rest (t : Slot n → ℝ) (A : Book L R) (B : Book R L) (i : Slot n) :=
  t i - (A.amount i + B.amount i)

def share (P : ℝ) (t : Slot n → ℝ) (A : Book L R) (B : Book R L) (i : Slot n) :=
  if space P A B = 0 then t i / P else rest t A B i / space P A B

def pool (P : ℝ) (A : Book L R) (B : Book R L) (i : Slot n) (z : Tuple Seed n) :=
  slack P A B + (A.returns i z + B.returns i z)

def mix (P : ℝ) (t : Slot n → ℝ) (A : Book L R) (B : Book R L) (i : Slot n)
    (z : Tuple Seed n) :=
  ((A.ticket i).win z + (B.ticket i).win z) + share P t A B i * pool P A B i z

include C

lemma swap : Ledger P t B A :=
  ⟨C.total,C.empty,fun i => (add_comm _ _).trans_le (C.cell i),(add_comm _ _).trans_le C.costs⟩

lemma t_nonneg (i) : 0 ≤ t i :=
  (add_nonneg (A.nonneg _) (B.nonneg _)).trans (C.cell i)

lemma total_nonneg : 0 ≤ P :=
  C.total ▸ Finset.sum_nonneg fun i _ => C.t_nonneg i

lemma sum_rest : ∑ i, rest t A B i = space P A B := by
  simp only [rest,space,Finset.sum_sub_distrib,Finset.sum_add_distrib,C.total]

lemma rest_nonneg (i) : 0 ≤ rest t A B i := sub_nonneg.mpr (C.cell i)

lemma space_nonneg : 0 ≤ space P A B :=
  C.sum_rest ▸ Finset.sum_nonneg fun i _ => C.rest_nonneg i

lemma share_nonneg (i) : 0 ≤ share P t A B i := by
  unfold share
  split
  · exact div_nonneg (C.t_nonneg _) C.total_nonneg
  · exact div_nonneg (C.rest_nonneg _) C.space_nonneg

lemma share_zero {i} (hi : ¬Proper i) : share P t A B i = 0 := by
  have a := le_antisymm ((A.priceHigh i).trans_eq (A.priceZero i hi)) (A.nonneg i)
  have b := le_antisymm ((B.priceHigh i).trans_eq (B.priceZero i hi)) (B.nonneg i)
  simp [share,rest,C.empty i hi,a,b]

lemma share_pays (i) : share P t A B i * space P A B = rest t A B i := by
  unfold share
  split
  · next hs =>
    rw [hs,mul_zero]
    have u := Finset.single_le_sum (f := rest t A B) (fun j _ => C.rest_nonneg j)
      (Finset.mem_univ i)
    rw [C.sum_rest,hs] at u
    exact le_antisymm (C.rest_nonneg i) u
  · next hs => exact div_mul_cancel₀ _ hs

lemma sum_share (hp : 0 < P) : ∑ i, share P t A B i = 1 := by
  by_cases h : space P A B = 0
  · simp only [share,h,ite_true,← Finset.sum_div,C.total,div_self hp.ne']
  · simp only [share,h,ite_false,← Finset.sum_div,C.sum_rest,div_self h]

lemma clean_mix (i) : Clean (mix P t A B i) :=
  ((A.ticket i).wins.plus (B.ticket i).wins).plus
    (((Clean.const (sub_nonneg.mpr C.costs)).plus
      ((A.clean_returns i).plus (B.clean_returns i))).scale (C.share_nonneg i))

lemma zero_mix {i} (hi : ¬Proper i) {z : Tuple Seed n} (hz : Injective (tags z)) :
    mix P t A B i z = 0 := by simp [mix,A.win_empty hi hz,B.win_empty hi hz,C.share_zero hi]

omit C in
lemma swap_mix (P : ℝ) (t : Slot n → ℝ) (A : Book L R) (B : Book R L)
    (i : Slot n) (z : Tuple Seed n) : mix P t A B i z = mix P t B A i z := by
  unfold mix share space rest pool slack
  rw [add_comm (A.amount i),add_comm ((A.ticket i).win z),add_comm (A.returns i z),
    add_comm (∑ i, A.price i),add_comm (∑ i, A.amount i)]

end Ledger

end Roles
end FinitePoissonSplitting
