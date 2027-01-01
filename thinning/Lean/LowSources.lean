module

public import TripleDraw
public import LargeSources
public import PairTickets

@[expose] public section

/-!
# The remaining inputs for singletons and pairs on different circles
-/
open MeasureTheory Set Filter IIDCloud
open scoped Classical
noncomputable section
namespace EquivariantThinning.Tori.Large
open TV Counts CircleRows Bands Rounding

variable {I : Type*} [Fintype I] {a b : ℝ} {m n r j k d t : ℕ}

namespace Stock
variable (T : Tickets I k) (D : Draw I t d)

def doubles (y : I → ℕ) :=
  {z | ∃ (i : I) (u : Option (Fin k)), y = rowOf {i} ∧ z = T.row (i,u)}

def repeated (y : I → ℕ) :=
  {z | flat y ∧ length y = 2 ∧ ∃ i, 0 < y i ∧ z = duplicate y i}

def triples (y : I → ℕ) :=
  {z | ∃ r : Σ x : Request I, Fin (need t d x), y = rowOf (labels r.1) ∧ z = rowOf (D.take r).val}

def extra (y : I → ℕ) := doubles T y ∪ repeated y
def low (y : I → ℕ) := extra T y ∪ triples D y

variable {T D} {y z v : I → ℕ}

lemma double_len (h : z ∈ doubles T y) : length z = 2 := by
  obtain ⟨i,u,_,rfl⟩ := h
  exact T.row_length _

lemma repeated_shape (h : z ∈ repeated y) :
    length z = 3 ∧ (support z).card = 2 ∧ support z = support y := by
  obtain ⟨f,u,i,p,rfl⟩ := h
  rw [duplicate_length,u,duplicate_support p,← rowOf_len,rowOf_support f,u]
  exact ⟨rfl,rfl,rfl⟩

lemma triple_shape (h : z ∈ triples D y) :
    length z = 3 ∧ (support z).card = 3 := by
  obtain ⟨r,_,rfl⟩ := h
  simp only [rowOf_len,size,support_rowOf,and_self]

lemma lower_shapes (h : z ∈ extra T y) :
    length z = 2 ∨ length z = 3 ∧ (support z).card = 2 :=
  h.imp double_len fun q => ⟨(repeated_shape q).1,(repeated_shape q).2.1⟩

lemma no_overlap (T : Tickets I k) (D : Draw I t d) (y v : I → ℕ) :
    Disjoint (extra T y) (triples D v) := by
  apply disjoint_left.mpr
  intro z h q
  have r := lower_shapes h
  have e := triple_shape q
  omega

theorem unused (h : z ∈ low T D y) : ¬usable z := by
  unfold usable
  rcases h with h|h
  · have := lower_shapes h; omega
  have := triple_shape h
  omega

lemma extra_unique (h : z ∈ extra T y) (q : z ∈ extra T v) : y = v := by
  rcases h with h|h <;> rcases q with q|q
  · obtain ⟨i,u,rfl,rfl⟩ := h
    obtain ⟨j,w,rfl,e⟩ := q
    rw [show i = j from congrArg Prod.fst (T.injective e)]
  · have := double_len h; have := repeated_shape q; omega
  · have := double_len q; have := repeated_shape h; omega
  have e := (repeated_shape h).2.2.symm.trans (repeated_shape q).2.2
  rw [← rowOf_support h.1,e,rowOf_support q.1]

theorem unique (h : z ∈ low T D y) (q : z ∈ low T D v) : y = v := by
  rcases h with h|h <;> rcases q with q|q
  · exact extra_unique h q
  · exact (disjoint_left.mp (no_overlap T D y v) h q).elim
  · exact (disjoint_left.mp (no_overlap T D v y) q h).elim
  obtain ⟨r,rfl,rfl⟩ := h
  obtain ⟨s,rfl,e⟩ := q
  rw [D.inj (Subtype.ext (rowOf_inj e))]

end Stock

end EquivariantThinning.Tori.Large
