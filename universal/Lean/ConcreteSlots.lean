module

public import SiteData
public import SlotInverse

@[expose] public section

/-!
# From any separated skeleton rule to independent invertible marks
-/
open MeasureTheory Set Function Metric
open scoped ENNReal NNReal
noncomputable section
namespace UniversalPoisson.Sites.Candidates.Realized
open Config Codes UniversalPoisson.Tree

variable {E : Type*} [MetricSpace E] [MeasurableSpace E]
    [StandardBorelSpace E] [SecondCountableTopology E] [OpensMeasurableSpace E] [Nonempty E]
    {η : Measure E} {C : Candidates E} (a : C.Realized) (o : E)

theorem one_inner {x : Config E} (hx : x ∈ a.plentiful) (i : ℕ) :
    x.pts ∩ inner (key o i (a.describe x)).2 = {a.read o i x} := by
  have h := a.occ o i hx
  apply Set.Subset.antisymm
  · intro y hy
    have hh : y ∈ x.pts ∩ guard (numbered o (a.active x) i) := ⟨hy.1,small hy.2⟩
    rw [h.2.2] at hh
    exact hh
  · exact singleton_subset_iff.mpr ⟨C.occupant_mem h,h.2.1⟩

theorem relocate {x : Config E} (hx : x ∈ a.plentiful)
    (i : ℕ) (w : E) (hw : w ∈ inner (key o i (a.describe x)).2) :
    let y := Config.move x (a.read o i x) w
    y ∈ a.plentiful ∧ a.describe y = a.describe x ∧ a.read o i y = w ∧
      ∀ j, j ≠ i → a.read o j y = a.read o j x := by
  have h := a.occ o i hx
  let y := Config.move x (a.read o i x) w
  have e : a.active y = a.active x := a.same_active h hw
  obtain ⟨h',_,others⟩ := C.replace h hw
  refine ⟨show (a.active y).pts.Infinite by rw [e]; exact hx,a.same_data h hw,?_,?_⟩
  · change a.holder (y,numbered o (a.active y) i) = w
    rw [e]
    exact a.holder_eq (x := y) h'
  · intro j ne
    have n := (numbered_injective o hx).ne ne
    have b : C.occupied y.pts (numbered o (a.active x) j) (a.read o j x) :=
      (others _ n _).mpr (a.occ o j hx)
    change a.holder (y,numbered o (a.active y) j) = _
    rw [e]
    exact a.holder_eq b

omit [StandardBorelSpace E] [Nonempty E] in
theorem inner_cells (pos : ∀ c : E, η (inner c) ≠ 0)
    (fin : ∀ c : E, η (inner c) ≠ ∞) :
    Cells η (fun q : Label E => inner q.2) where
  graph := measurableSet_lt (measurable_snd.dist measurable_fst.snd) measurable_const
  pos t := pos t.2
  finite t := fin t.2

def slots (cells : Cells η (fun q : Label E => inner q.2))
    (code : Code (Label E) E (fun q => normalized η (inner q.2))) :
    Slots η ℕ (Data E) (Label E) where
  good := a.plentiful
  good_meas := a.plentiful_meas
  publicData := a.describe
  data_meas := a.describe_meas
  point := a.read o
  point_meas := a.read_meas o
  key := key o
  key_meas := key_meas o
  center := Prod.snd
  cells := cells
  codec := code
  slot _ hx := a.one_inner o hx
  stable _ hx := a.relocate o hx
  identify := a.identify o

theorem site_isomorphism [SFinite η] [NullSingletonClass η] {r : ℝ≥0}
    {μ : Measure (Config E)} (P : Poisson η r μ) (g : ∀ᵐ x ∂μ, x ∈ a.plentiful)
    (cells : Cells η (fun q : Label E => inner q.2))
    (code : Code (Label E) E (fun q => normalized η (inner q.2))) :
    IsoAt μ ((μ.map a.describe).prod (Forest.seeds ℕ)) (a.slots o cells code).display :=
  (a.slots o cells code).slot_iso P g

end UniversalPoisson.Sites.Candidates.Realized
