module

public import LowPayments
public import ScaleBlocks

@[expose] public section

/-!
# Funding every low target for an entire block of scale coordinates
-/
open MeasureTheory Set Filter IIDCloud
open scoped Classical
noncomputable section
namespace EquivariantThinning.Tori.Large
open TV Counts CircleRows Bands Rounding

variable {I : Type*} [Fintype I] {a b : ℝ} {m n r j k d t : ℕ}

local notation "M" => Fintype.card I

lemma entries_flat {y : I → ℕ} (u : (support y).card = length y) : flat y := by
  intro i
  by_contra! v
  have l (j) : rowOf (support y) j ≤ y j := by
    simp only [rowOf,support_iff]
    split <;> omega
  have s : length (rowOf (support y)) < length y :=
    Finset.sum_lt_sum (fun j _ => l j) ⟨i,Finset.mem_univ i,(no_dup _ _).trans_lt v⟩
  rw [rowOf_len,u] at s
  exact lt_irrefl _ s

lemma low_cases {y : I → ℕ} (u : 0 < length y) (q : ¬high y) :
    (∃ i, y = rowOf {i}) ∨ (∃ s : Layer I 2, y = rowOf s.val) := by
  have p := Finset.card_pos.mpr (support_positive u)
  have t := card_support y
  unfold high at q
  have r := entries_flat (y := y) (by omega)
  rcases (show (support y).card = 1 ∨ (support y).card = 2 by omega) with e|e
  · obtain ⟨i,x⟩ := Finset.card_eq_one.mp e
    exact Or.inl ⟨i,(rowOf_support r).symm.trans (congrArg rowOf x)⟩
  exact Or.inr ⟨⟨_,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,e⟩⟩,(rowOf_support r).symm⟩

namespace Stock
variable (T : Tickets I k)
variable (D : Draw I t (pairsDue (Fintype.card I) a b))

lemma single (w : Window M a b) (e : Block M a b k t) (i : I) :
    Payment a (rowOf {i}) (CircleRows.weight b (rowOf {i})) (low T D (rowOf {i})) := by
  let q := (⟨{i},Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,Finset.card_singleton _⟩⟩ : Layer I 1)
  have p : Payment a (rowOf {i}) (t * orbit M a 3) (triples D (rowOf {i})) :=
    triples_payment D w.pos.le (.inl q)
  have l := (mixed_payment T w.pos.le i (w.amount e)).widen
    (show doubles T (rowOf {i}) ⊆ extra T (rowOf {i}) from subset_union_left)
  have g := l.add p (no_overlap T D _ _)
  rw [show k * orbit M a 2 + (orbit M b 1 - k * orbit M a 2 - t * orbit M a 3) +
    t * orbit M a 3 = orbit M b 1 by ring] at g
  rw [show CircleRows.weight b (rowOf {i}) = orbit M b 1 from rowOf_weight q]
  exact g

lemma pair (w : Window M a b) (s : Layer I 2) :
    Payment a (rowOf s.val) (CircleRows.weight b (rowOf s.val)) (low T D (rowOf s.val)) := by
  have p : Payment a (rowOf s.val) (pairsDue M a b * orbit M a 3) (triples D (rowOf s.val)) :=
    triples_payment D w.pos.le (.inr s)
  have l := (pair_cut s w.pair_remainder).widen
    (show repeated (rowOf s.val) ⊆ extra T (rowOf s.val) from subset_union_right)
  have g := l.add p (no_overlap T D _ _)
  rw [sub_add_cancel] at g
  rw [rowOf_weight]
  exact g

lemma low_payment (w : Window M a b) (e : Block M a b k t) {y : I → ℕ}
    (u : 0 < length y) (q : ¬high y) :
    Payment a y (CircleRows.weight b y) (low T D y) := by
  rcases low_cases u q with ⟨i,rfl⟩|⟨s,rfl⟩
  · exact single T D w e i
  exact pair T D w s

end Stock

end EquivariantThinning.Tori.Large
