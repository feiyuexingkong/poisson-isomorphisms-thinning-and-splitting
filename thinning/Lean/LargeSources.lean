module

public import TwoFresh
public import ExtraDemand

@[expose] public section

/-!
# Disjoint pools of inputs for every high target and each same-circle doublet
-/
open MeasureTheory Set Filter IIDCloud
open scoped Classical
noncomputable section
namespace EquivariantThinning.Tori.Large
open TV Counts CircleRows Bands Rounding

variable {I : Type*} [Fintype I] {a b : ℝ} {m n r j k d t : ℕ}

def high (y : I → ℕ) := 2 ≤ length y ∧ (3 ≤ length y ∨ (support y).card = 1)
def usable (z : I → ℕ) := 4 ≤ length z ∨ (length z = 3 ∧ (support z).card = 1)

namespace Pools
variable (R : Anchor I)

def main (y : I → ℕ) := duplicate y (R.index (support y))

structure Bonus (y : I → ℕ) (C : Finset I) : Prop where
  grows : support y ⊆ C
  size : C.card = (support y).card + 2
  outside : R.index C ∉ support y
  stamp : (support y).card = 1 ∨ Stamp R.extra (support y) C

def sources (y : I → ℕ) := {z | z = main R y ∨ ∃ C, Bonus R y C ∧ z = extend y C}

variable {R} {y v z : I → ℕ} {C : Finset I}

lemma main_member (R : Anchor I) (h : high y) : 0 < y (R.index (support y)) :=
  (support_iff _ _).mp (R.member _ (support_positive (by have := h.1; omega)))

lemma main_support (R : Anchor I) (h : high y) : support (main R y) = support y :=
  duplicate_support (main_member R h)

lemma main_unique (h : high y) (k : high v) (e : main R y = main R v) : y = v := by
  have a : support y = support v := by rw [← main_support R h,e,main_support R k]
  funext i
  have f := congrFun e i
  simp only [main,duplicate,a,add_left_inj] at f
  exact f

lemma Bonus.not_main (c : Bonus R y C) (h : high v) : main R v ≠ extend y C := by
  intro e
  have w : support v = C := by rw [← main_support R h,e,extend_support c.grows]
  have q := main_member R h
  have u := congrFun e (R.index C)
  rw [main,duplicate,w,ite_eq_left rfl,extend_new _ _ _ (R.member C
    (Finset.card_pos.mp (by rw [c.size]; omega))) c.outside] at u
  rw [w] at q
  omega

lemma solo_count (k : (support y).card = 1) :
    ∃ i, support y = {i} ∧ y i = length y := by
  obtain ⟨i,p⟩ := Finset.card_eq_one.mp k
  refine ⟨i,p,?_⟩
  symm
  refine Finset.sum_eq_single_of_mem i (Finset.mem_univ _) fun j _ e => Nat.eq_zero_of_not_pos ?_
  intro a
  have s := (support_iff y j).mpr a
  rw [p] at s
  exact e (Finset.mem_singleton.mp s)

lemma Bonus.unique (h : high y) (a : Bonus R y C) (b : Bonus R v C)
    (e : extend y C = extend v C) : y = v := by
  have w : (support y).card = (support v).card := Nat.add_right_cancel (a.size.symm.trans b.size)
  have u : support y = support v := by
    by_cases q : (support y).card = 1
    · obtain ⟨i,x,z⟩ := solo_count q
      obtain ⟨j,f,_⟩ := solo_count (w.symm.trans q)
      have ix : i ∈ support y := by simp [x]
      have a1 := congrFun e i
      rw [extend_has _ _ _ ix,z] at a1
      by_cases t : i ∈ support v
      · rw [x,f,Finset.singleton_inj]
        rwa [f,Finset.mem_singleton] at t
      rw [extend_new _ _ _ (a.grows ix) t] at a1
      have := h.1
      omega
    exact (a.stamp.resolve_left q).unique (b.stamp.resolve_left (w ▸ q))
  funext i
  by_cases x : i ∈ support y
  · rw [← extend_has _ C i x,e,extend_has _ _ _ (u ▸ x)]
  have t : i ∉ support v := u ▸ x
  simp only [support_iff,not_lt,Nat.le_zero] at x t
  exact x.trans t.symm

theorem unique (h : high y) (k : high v) (s : z ∈ sources R y) (t : z ∈ sources R v) : y = v := by
  rcases s with l|⟨C,c,l⟩ <;> rcases t with u|⟨A,b,u⟩
  · exact main_unique h k (l.symm.trans u)
  · exact (b.not_main h (l.symm.trans u)).elim
  · exact (c.not_main k (u.symm.trans l)).elim
  have e := l.symm.trans u
  have d : C = A := by rw [← extend_support c.grows,e,extend_support b.grows]
  subst A
  exact Bonus.unique h c b e

theorem used (h : high y) (s : z ∈ sources R y) : usable z := by
  rcases s with rfl|⟨C,c,rfl⟩
  · rw [usable,main_support R h,main,duplicate_length]
    have := h.1
    rcases h.2 with u|u <;> omega
  exact Or.inl (by rw [extend_len c.grows c.size]; have := h.1; omega)

end Pools

end EquivariantThinning.Tori.Large
