module

public import PalmCompletion

@[expose] public section

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry.Palm


namespace Line

variable {A : Type*} (len : A → ℝ)

/-- A midpoint carries the *whole* interval record, not just a point mark. -/
def mid (p : State A) (i : ℤ) := (point len p i + point len p (i+1)) / 2

def has (p : State A) (t : ℝ) : Option A → Prop
  | none => ∃ i, point len p i = t
  | some a => ∃ i, mid len p i = t ∧ p.1 i = a

def Agree (n : ℕ) (p q : State A) : Prop :=
  ∀ t ∈ Icc (-(n:ℝ)) n, ∀ a, has len p t a ↔ has len q t a

def view (τ : A → A) : View (State A) where
  agree := Agree len
  shift := translate len
  reflect := reflect len τ

variable {len} {p q : State A} {n : ℕ}

lemma Agree.symm (h : Agree len n p q) : Agree len n q p :=
  fun t ht a => (h t ht a).symm

lemma Agree.down (h : Agree len n p q) {j : ℕ} (hj : j ≤ n) : Agree len j p q :=
  fun t ht a => h t (Icc_subset_Icc (neg_le_neg (Nat.cast_le.mpr hj))
    (Nat.cast_le.mpr hj) ht) a

lemma point_strict (hp : Good len p.1) : StrictMono (point len p) :=
  fun _ _ h => sub_lt_sub_right (hp.mono h) _

lemma mid_strict (hp : Good len p.1) : StrictMono (mid len p) := by
  intro i j h
  have k := point_strict (p := p) hp
  exact div_lt_div_of_pos_right (add_lt_add (k h) (k (by omega))) (by norm_num)

lemma mid_inside (hp : Good len p.1) (i : ℤ) :
    point len p i < mid len p i ∧ mid len p i < point len p (i+1) := by
  have h := point_strict (p := p) hp (show i < i+1 by omega)
  unfold mid
  constructor <;> linarith

lemma zero_interval (hp : Valid len p) : 0 ∈ Ico (point len p 0) (point len p 1) := by
  rw [mem_Ico,point,point,pos_zero,pos_one,sub_le_iff_le_add,zero_add,sub_pos]
  exact hp.2

lemma point_step (p : State A) (i : ℤ) :
    point len p (i+1) = point len p i + len (p.1 i) := by
  rw [point,point,pos_succ]
  abel

end Line
end RenewalSymmetry.Palm
