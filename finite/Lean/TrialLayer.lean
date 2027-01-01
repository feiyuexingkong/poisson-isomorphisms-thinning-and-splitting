module

public import FullGate
public import LowSupport
public import LayerError

@[expose] public section

/-! # A complete finite decision layer, including all endpoint masses -/
open MeasureTheory Set Filter Function IIDCloud PoissonGroups EquivariantThinning.Cube
open UniversalPoisson.Codes
noncomputable section
namespace FinitePoissonSplitting
namespace Roles


open Trial

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} {n : ℕ}

def tail (n : ℕ) : Slot n := (initial n).all
def head (n : ℕ) : Slot n := (terminal n).all

lemma tail_val (n : ℕ) : (tail n).val = n := rfl
lemma head_val (n : ℕ) : (head n).val = 0 := (initial_terminal n).swap.all_zero

lemma head_tail (hn : 0 < n) : head n ≠ tail n := by
  intro h
  exact hn.ne (by simpa [head_val,tail_val] using congrArg Fin.val h)

lemma nonproper (i : Slot n) : ¬Proper i ↔ i = head n ∨ i = tail n := by
  rw [Proper,Fin.ext_iff,Fin.ext_iff,head_val,tail_val]
  omega

lemma proper_ne {i : Slot n} (hi : Proper i) : i ≠ head n ∧ i ≠ tail n :=
  not_or.mp (fun h => (nonproper i).mpr h hi)

structure Layer (n : ℕ) where
  p : ℝ
  t : Slot n → ℝ
  T : Slot n → ℝ
  A : Window
  B : Window
  L : Book (initial n) (terminal n)
  R : Book (terminal n) (initial n)
  P : ℝ
  hn : 0 < n
  hp : 0 < p
  ends : Ends A B
  gates : p * (1-(A.rate+B.rate)) = P
  ah : p*A.rate = t (tail n)
  bh : p*B.rate = t (head n)
  ordinary : ∀ i, Proper i → T i = t i
  plan : Ledger P T L R

namespace Layer
variable (D : Layer n)

def inside (i : Slot n) := Ledger.mix D.P D.T D.L D.R i

def share (i : Slot n) (z : Tuple Seed n) :=
  D.p / D.P * (live D.A D.B z * D.inside i z)

def raw (i : Slot n) (z : Tuple Seed n) :=
  ((if i = tail n then D.p * D.A.scan z else 0) +
    (if i = head n then D.p * D.B.scan z else 0)) + D.share i z

lemma raw_meas (i : Slot n) : Measurable (D.raw i) := by
  have ms : Measurable (D.share i) := measurable_const.mul
    ((Ends.live_meas D.A D.B).mul (D.plan.clean_mix i).meas)
  unfold raw
  refine Measurable.add (Measurable.add ?_ ?_) ms
  · by_cases h : i = tail n
    · simp only [h,ite_true]
      exact measurable_const.mul D.A.scan_meas
    · simp only [h,ite_false]
      exact measurable_const
  · by_cases h : i = head n
    · simp only [h,ite_true]
      exact measurable_const.mul D.B.scan_meas
    · simp only [h,ite_false]
      exact measurable_const

lemma raw_nonneg (i) (z : Tuple Seed n) : 0 ≤ D.raw i z := by
  refine add_nonneg (add_nonneg ?_ ?_)
    (mul_nonneg (div_nonneg D.hp.le D.plan.total_nonneg)
      (mul_nonneg (D.ends.live_nonneg _) ((D.plan.clean_mix i).nonneg _)))
  · split
    · exact mul_nonneg D.hp.le (D.A.scan_bounds _).1
    · exact le_rfl
  · split
    · exact mul_nonneg D.hp.le (D.B.scan_bounds _).1
    · exact le_rfl

lemma share_total {z : Tuple Seed n} (hz : Injective (tags z)) :
    ∑ i, ∑ π : Perm n, D.share i (perm π z) = num n * D.p * live D.A D.B z := by
  simp only [share,Ends.live_perm,← Finset.mul_sum]
  rcases D.plan.total_nonneg.eq_or_lt with h|h
  · have v : 1-(D.A.rate+D.B.rate) = 0 :=
      (mul_eq_zero.mp (D.gates.trans h.symm)).resolve_left D.hp.ne'
    rw [D.ends.live_zero (sub_eq_zero.mp v).symm]
    ring
  · unfold inside
    rw [D.plan.mix_total h hz]
    field_simp

lemma total {z : Tuple Seed n} (hz : Injective (tags z)) :
    ∑ i, ∑ π : Perm n, D.raw i (perm π z) = num n * D.p := by
  have e (π : Perm n) : D.A.scan (perm π z) = D.A.scan z := D.A.scan_perm z π
  have f (π : Perm n) : D.B.scan (perm π z) = D.B.scan z := D.B.scan_perm z π
  simp only [raw,e,f,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,← Finset.mul_sum,Finset.sum_ite_eq',Finset.mem_univ,ite_true,D.share_total hz]
  unfold live num
  ring

lemma left {z : Tuple Seed n} (hz : Injective (tags z)) :
    D.raw (tail n) z = D.p * D.A.scan z := by
  have e := D.plan.zero_mix ((nonproper _).mpr (Or.inr rfl)) hz
  simp only [raw,share,inside,e,ite_true,ite_eq_right (head_tail D.hn).symm,mul_zero,add_zero]

lemma right {z : Tuple Seed n} (hz : Injective (tags z)) :
    D.raw (head n) z = D.p * D.B.scan z := by
  have e := D.plan.zero_mix ((nonproper _).mpr (Or.inl rfl)) hz
  simp only [raw,share,inside,e,ite_true,ite_eq_right (head_tail D.hn),mul_zero,zero_add,add_zero]

lemma middle {i} (hi : Proper i) (z : Tuple Seed n) : D.raw i z = D.share i z := by
  simp only [raw,ite_eq_right (proper_ne hi).1,ite_eq_right (proper_ne hi).2,zero_add]

open Classical in
def checked (i : Slot n) (z : Tuple Seed n) :=
  if Injective (tags z) then D.raw i z else if i = tail n then D.p else 0

lemma checked_meas (i) : Measurable (D.checked i) :=
  Measurable.ite (tags_meas measurable_injective) (D.raw_meas _) measurable_const

lemma checked_good (i) {z : Tuple Seed n} (hz : Injective (tags z)) : D.checked i z = D.raw i z :=
  ite_eq_left hz

lemma checked_total (z : Tuple Seed n) :
    ∑ i, ∑ π : Perm n, D.checked i (perm π z) = num n * D.p := by
  have e (π : Perm n) : Injective (tags (perm π z)) ↔ Injective (tags z) := by
    constructor
    · intro h i j hij
      apply π.symm.injective
      apply h
      change tags z (π (π.symm i)) = tags z (π (π.symm j))
      simpa using hij
    · exact fun h => h.comp π.injective
  by_cases h : Injective (tags z)
  · simpa only [checked,e,h,ite_true] using D.total h
  · simp only [checked,e,h,ite_false,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      ← Finset.mul_sum,Finset.sum_ite_eq',Finset.mem_univ,ite_true,num]

def batch (d : Source ν) : Batch S n D.p where
  w i x := D.checked i (d.read ∘ x)
  meas i := (D.checked_meas _).comp (Measurable.of_eval fun j =>
    d.unpack.measurable.comp (measurable_pi_apply j))
  nonneg i x := by
    unfold checked
    split
    · exact D.raw_nonneg _ _
    · split
      · exact D.hp.le
      · exact le_rfl
  total x := D.checked_total (d.read ∘ x)
  pos := D.hp

end Layer

end Roles
end FinitePoissonSplitting
