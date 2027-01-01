module

public import ClusterOrder

@[expose] public section

/-! # Strict tests for the shape of a labeled cluster -/
open MeasureTheory Set Function Metric Filter
open scoped Topology
noncomputable section
namespace UniversalPoisson.Clusters

variable {E : Type*} [MetricSpace E] {n : ℕ}

def Ordered (p : Fin n → E) : Prop :=
  ∀ i j, i < j → ∃ k, k ≠ i ∧ k ≠ j ∧
    ∀ l, l ≠ i → l ≠ j → dist (p i) (p k) < dist (p j) (p l)

def Distinct (p : Fin n → E) : Prop :=
  ∀ i j k l, i < j → k < l → (i,j) ≠ (k,l) →
    dist (p i) (p j) ≠ dist (p k) (p l)

structure Shape (p : Fin n → E) : Prop where
  inj : Injective p
  tiny : ∀ i j, dist (p i) (p j) < 1/4
  distinct : Distinct p
  ordered : Ordered p

theorem Shape.inOrder {p : Fin n → E} (s : Shape p) : InOrder p := by
  intro i j hij
  obtain ⟨k,ki,kj,h⟩ := s.ordered i j hij
  refine ⟨_,mem_range_self k,s.inj.ne ki,s.inj.ne kj,?_⟩
  rintro _ ⟨l,rfl⟩ li lj
  exact h l (ne_of_apply_ne _ li) (ne_of_apply_ne _ lj)

theorem Shape.image {F : Type*} [MetricSpace F] {p : Fin n → E} (s : Shape p)
    (g : E ≃ᵢ F) : Shape (g ∘ p) := by
  refine ⟨g.injective.comp s.inj,?_,?_,?_⟩
  · simpa only [comp_apply,g.isometry.dist_eq] using s.tiny
  · unfold Distinct
    simpa only [Distinct,comp_apply,g.isometry.dist_eq] using (show Distinct p from s.distinct)
  · unfold Ordered
    simpa only [Ordered,comp_apply,g.isometry.dist_eq] using (show Ordered p from s.ordered)

theorem shape_open : IsOpen {p : Fin n → E | Shape p} := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  have h : Shape p := hp
  have c (i : Fin n) : Continuous (fun q : Fin n → E => q i) := continuous_apply i
  have e (i j) := (c i).dist (c j)
  have a : ∀ᶠ q in 𝓝 p, ∀ i j, i ≠ j → q i ≠ q j := by
    simp only [eventually_all]
    intro i j ne
    exact (isClosed_eq (c i) (c j)).isOpen_compl.mem_nhds (h.inj.ne ne)
  have b : ∀ᶠ q in 𝓝 p, ∀ i j, dist (q i) (q j) < 1/4 := by
    simp only [eventually_all]
    exact fun i j => (isOpen_lt (e i j) continuous_const).mem_nhds (h.tiny i j)
  have u : ∀ᶠ q in 𝓝 p, Distinct q := by
    simp only [Distinct,eventually_all]
    intro i j k l hi hk ne
    exact (isClosed_eq (e i j) (e k l)).isOpen_compl.mem_nhds (h.distinct i j k l hi hk ne)
  have v : ∀ᶠ q in 𝓝 p, Ordered q := by
    simp only [Ordered,eventually_all]
    intro i j hij
    obtain ⟨k,ki,kj,hk⟩ := h.ordered i j hij
    have w : ∀ᶠ q in 𝓝 p, ∀ l, l ≠ i → l ≠ j → dist (q i) (q k) < dist (q j) (q l) := by
      simp only [eventually_all]
      exact fun l li lj => (isOpen_lt (e i k) (e j l)).mem_nhds (hk l li lj)
    exact w.mono fun _ hw => ⟨k,ki,kj,hw⟩
  filter_upwards [a,b,u,v] with q ha hb hu hv
  exact ⟨fun {i j} eq => Classical.byContradiction fun ne => ha i j ne eq,hb,hu,hv⟩

end UniversalPoisson.Clusters
