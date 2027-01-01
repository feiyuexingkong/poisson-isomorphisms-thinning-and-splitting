module

public import SeedCharts

@[expose] public section

/-! # Almost sure finite determination on each finite family of blocks -/

open MeasureTheory Set Filter Function IIDCloud EquivariantThinning.Cube
open UniversalPoisson.Codes FinitePoissonSplitting
open scoped ENNReal

noncomputable section
namespace PoissonGroups
namespace Binary

variable {I S : Type*} [Infinite I] [MeasurableSpace S] [StandardBorelSpace S]
  {ν : Measure S} [IsProbabilityMeasure ν] [NullSingletonClass ν] {a b : ℝ}
  {A B : Coloring I S} {ha : 0 < a} {hb : 0 < b}
  {N : Nest I} {F H : Cloud S → Cloud S}

lemma occupied (ν : Measure S) [IsProbabilityMeasure ν] [NullSingletonClass ν] (ha : 0 < a) :
    ∀ᵐ X ∂clouds I ν ha, ∃ i, X i ≠ ∅ := by
  have := process_probability ν ha.le
  have h : (process ν a).real {∅} = Real.exp (-a) :=
    Marked.blank_prob (MeasurePreserving.id (process ν a))
  apply some_site I (P := fun Y : Cloud S => Y ≠ ∅) (measurableSet_singleton _).compl
  simp only [ne_eq,not_not]
  change (process ν a).real {∅} < 1
  rw [h]
  exact Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha)

omit [NullSingletonClass ν] in
theorem MarkedHierarchy.finitary (h : MarkedHierarchy N ν ha hb F H A B) :
    ∀ᵐ X ∂clouds I ν (add_pos ha hb), ∀ C : Finset I, ∃ D : Finset I,
      ∀ Y, (∀ i ∈ D, X i = Y i) → ∀ j ∈ C, A X j = A Y j ∧ B X j = B Y j := by
  classical
  filter_upwards [h.left.quasiMeasurePreserving.ae (occupied _ ha),
    h.right.quasiMeasurePreserving.ae (occupied _ hb)] with X hx hy
  obtain ⟨r,hr⟩ := hx
  obtain ⟨s,hs⟩ := hy
  choose k hk using fun i => N.cover i r
  choose l hl using fun i => N.cover i s
  intro C
  refine ⟨C.biUnion (fun i => N.cell i (max (k i) (l i))),?_⟩
  intro Y he i hi
  have eq (d) (hd : d ∈ N.cell i (max (k i) (l i))) :=
    he d (Finset.mem_biUnion.mpr ⟨i,hi,hd⟩)
  exact ⟨h.hereA X Y i _ eq (Or.inr ⟨s,N.mono i (le_max_right _ _) (hl i),hs⟩),
    h.hereB X Y i _ eq (Or.inr ⟨r,N.mono i (le_max_left _ _) (hk i),hr⟩)⟩

end Binary
end PoissonGroups
