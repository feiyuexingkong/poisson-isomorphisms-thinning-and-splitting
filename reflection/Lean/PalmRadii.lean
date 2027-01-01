module

public import PalmSubblocks
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry.Palm


namespace Line

variable {A X : Type*} (len : A → ℝ)

def left (n : ℕ) (p : State A) := index len (p.1,p.2 - n) - 1
def right (n : ℕ) (p : State A) := index len (p.1,p.2 + n) + 1

def handles (n : ℕ) (p : State A) (l r : ℤ) : Prop :=
  l ≤ 0 ∧ 0 < r ∧ point len p l < -(n:ℝ) ∧ (n:ℝ) < point len p r

def radius (p : State A) (l r : ℤ) :=
  ⌈max (-point len p l) (point len p r)⌉₊

lemma radius_bounds (p : State A) (l r : ℤ) :
    -(radius len p l r : ℝ) ≤ point len p l ∧ point len p r ≤ (radius len p l r : ℝ) := by
  have h : max (-point len p l) (point len p r) ≤ (radius len p l r : ℝ) := Nat.le_ceil _
  exact ⟨neg_le.mp ((le_max_left _ _).trans h), (le_max_right _ _).trans h⟩

variable {len}

lemma handles_window {p : State A} (hp : Valid len p) (n : ℕ) :
    handles len n p (left len n p) (right len n p) := by
  have a := (index_hit (p := (p.1,p.2-n)) hp.1).1
  have b := (index_hit (p := (p.1,p.2+n)) hp.1).2
  have hl : point len p (left len n p) < -(n:ℝ) := by
    rw [point,left,sub_lt_iff_lt_add]
    have t := hp.1.mono (show index len (p.1,p.2-n)-1 < index len (p.1,p.2-n) by omega)
    rw [add_comm, ← sub_eq_add_neg]
    exact t.trans_le a
  have hr : (n:ℝ) < point len p (right len n p) := by
    rw [point,right,lt_sub_iff_add_lt,add_comm]
    exact b
  have m := point_strict (p := p) hp.1
  have z := zero_interval hp
  have ll : left len n p < 1 := m.lt_iff_lt.mp
    ((hl.trans_le (neg_nonpos.mpr (Nat.cast_nonneg n))).trans z.2)
  exact ⟨by omega,m.lt_iff_lt.mp (z.1.trans_lt ((Nat.cast_nonneg n).trans_lt hr)),hl,hr⟩

variable [MeasurableSpace A] [MeasurableSpace X]

lemma left_meas (hl : Measurable len) (n : ℕ) : Measurable (left len n) :=
  (measurable_of_countable fun i : ℤ => i-1).comp
    ((index_meas hl).comp (measurable_fst.prodMk (measurable_snd.sub measurable_const)))

lemma right_meas (hl : Measurable len) (n : ℕ) : Measurable (right len n) :=
  (measurable_of_countable fun i : ℤ => i+1).comp
    ((index_meas hl).comp (measurable_fst.prodMk (measurable_snd.add measurable_const)))

lemma radius_meas (hl : Measurable len) {a : X → State A} {l r : X → ℤ} (ha : Measurable a)
    (ml : Measurable l) (mr : Measurable r) :
    Measurable (fun x => radius len (a x) (l x) (r x)) := by
  have m : Measurable (fun q : State A × ℤ => point len q.1 q.2) :=
    measurable_from_prod_countable_left fun i => point_meas hl i
  exact ((m.comp (ha.prodMk ml)).neg.max (m.comp (ha.prodMk mr))).nat_ceil

end Line
end RenewalSymmetry.Palm
