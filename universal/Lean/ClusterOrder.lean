module

public import FrameCoordinates

@[expose] public section

/-!
# Labeling the vertices of an isolated cluster

To compare the two increasing distance lists at vertices x and y,
cancel their common edge. With distinct lengths the smaller first
remaining entry decides the lexicographic comparison.
-/
open MeasureTheory Set Function Metric
noncomputable section
namespace UniversalPoisson.Clusters

variable {E : Type*} [MetricSpace E] {n : ℕ}

def earlier (A : Set E) (x y : E) : Prop :=
  ∃ z ∈ A, z ≠ x ∧ z ≠ y ∧ ∀ w ∈ A, w ≠ x → w ≠ y → dist x z < dist y w

theorem asymmetric {A : Set E} {x y : E} (h : earlier A x y) :
    ¬ earlier A y x := by
  obtain ⟨z,hz,ax,ay,hz'⟩ := h
  rintro ⟨w,hw,by',bx,hw'⟩
  exact (hz' w hw bx by').not_ge (hw' z hz ay ax).le

def InOrder (p : Fin n → E) : Prop :=
  ∀ i j, i < j → earlier (range p) (p i) (p j)

theorem unique {p q : Fin n → E} (hp : InOrder p) (hq : InOrder q)
    (eq : range p = range q) : p = q := by
  choose f hf using (show ∀ i, ∃ j, q j = p i from fun i => by
    change p i ∈ range q
    rw [← eq]
    exact mem_range_self i)
  have mono : StrictMono f := by
    intro i j hij
    have h := hp _ _ hij
    rw [eq,← hf i,← hf j] at h
    rcases lt_trichotomy (f i) (f j) with a|a|a
    · exact a
    · rw [a] at h
      exact (asymmetric h h).elim
    · exact (asymmetric h (hq _ _ a)).elim
  funext i
  have e : i = f i := le_antisymm mono.le_apply (mono.dual.le_apply (x := i))
  exact ((congrArg q e).trans (hf i)).symm

end UniversalPoisson.Clusters
