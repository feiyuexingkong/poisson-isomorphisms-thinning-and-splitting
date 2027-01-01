module

public import CommonBorel
public import ProductLocal

@[expose] public section

/-! # Absorption in the actual marked chart -/
open Set Function Metric MeasureTheory Filter Bornology
open scoped NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Local
open Config Sites Clusters Levels Frames Codes UniversalPoisson.Tree UniversalPoisson.Tree.Forest

variable {d : ℕ} [NeZero d] {r b : ℝ≥0} {μ ν : Measure (Process d)}

abbrev entry (y : Process d) := openMarks (read y)
abbrev chart (y : Process d) := (entry y).1
abbrev noise (y : Process d) := (entry y).2
abbrev CodeTable (d : ℕ) := State d → Idx → Node d
abbrev Triplet (d : ℕ) := State d × Process d × (Idx → ℝ)

def record (t : CodeTable d) (p : Triplet d) :=
  (Levels.cells d).onActive (nodes p.1) (t p.1) p.2

def feed (t : CodeTable d) (a y : Process d) : State d :=
  closeMarks (keepFirst (record t) (beforeTree read (a,y)))

structure AbsStep (t : CodeTable d) (a y z : Process d) : Prop extends Rewrite y z where
  reg : Regular (chart y)
  inj : Injective (chart y).2
  actual : ∀ i : nodes (chart y), t (chart y) i.val = label reg i
  code : read z = feed t a y

theorem AbsStep.stored {t : CodeTable d} {a y z : Process d} (h : AbsStep t a y z) (i : ℕ) :
    mark z (pt (chart y) i) =
      hide ((chart y).2,record t (chart y,a,noise y)) i := by
  have e : (read z).2 i = (feed t a y).2 i :=
    congrArg (fun p : State d => p.2 i) h.code
  rw [read_mark,h.equal] at e
  exact e

omit [NeZero d] in
theorem base_probability {H : Type*} [MeasurableSpace H] {f : Process d → H}
    (m : Measurable f) [IsProbabilityMeasure μ] : IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply m MeasurableSet.univ,preimage_univ,measure_univ]⟩

theorem before (Q : Poisson volume b ν) (hb : 0 < b) [IsProbabilityMeasure μ] :
    IsoAt (μ.prod ν) ((law ν).prod (μ.prod (seeds Idx))) (beforeTree read) := by
  have := Q.prob
  have pr : IsProbabilityMeasure (ν.map data) := base_probability (realized d).describe_meas
  exact (IsoAt.rotate _ _ _).comp ((IsoAt.identity μ).prod
    ((openMarks_iso (ν.map data) ℕ).comp (site_decomposition Q hb)))

end UniversalPoisson.Local
