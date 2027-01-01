module

public import Occupied

@[expose] public section

/-!
# Public information of a configuration

Public information consists of the occupied centers, the close-point
skeleton, and the configuration outside all their inner balls. Its
definition is also used on configurations with only finitely many sites.
-/
open MeasureTheory Set Function Metric
noncomputable section
namespace UniversalPoisson.Sites
open Config

abbrev Data (E : Type*) [MetricSpace E] := Config E × Config E × Config E
abbrev Label (E : Type*) [MetricSpace E] := Config E × E

variable {E : Type*} [MetricSpace E]

def exposed (u : Config E) : Set E := {z | ¬∃ b ∈ u.pts, z ∈ inner b}

variable [MeasurableSpace E] {C : Candidates E} (a : C.Realized)
namespace Candidates.Realized

def erased (x : Config E) : Config E := cut (exposed (a.active x)) x
def describe (x : Config E) : Data E := (a.active x,core x,a.erased x)

theorem same_active {x : Config E} {c z w : E}
    (h : C.occupied x.pts c z) (hw : w ∈ inner c) :
    a.active (Config.move x z w) = a.active x := by
  obtain ⟨h',_,other⟩ := C.replace h hw
  apply Config.ext
  ext b
  rw [a.in_active,a.in_active]
  by_cases he : b = c
  · subst b
    exact iff_of_true ⟨_,h'⟩ ⟨_,h⟩
  exact exists_congr fun v => other _ he v

theorem same_data {x : Config E} {c z w : E}
    (h : C.occupied x.pts c z) (hw : w ∈ inner c) :
    a.describe (Config.move x z w) = a.describe x := by
  have e := a.same_active h hw
  have hs : core (Config.move x z w) = core x := Config.ext (C.replace h hw).2.1
  refine Prod.ext e (Prod.ext hs ?_)
  have hc : c ∈ (a.active x).pts := a.in_active.mpr ⟨z,h⟩
  have nz : z ∉ exposed (a.active x) := fun hz => hz ⟨_,hc,h.2.1⟩
  have nw : w ∉ exposed (a.active x) := fun hn => hn ⟨_,hc,hw⟩
  change a.erased (Config.move x z w) = a.erased x
  unfold erased
  rw [e]
  ext v
  change v ∈ insert w (x.pts ∩ {z}ᶜ) ∩ exposed (a.active x) ↔
    v ∈ x.pts ∩ exposed (a.active x)
  simp only [mem_inter_iff,mem_insert_iff,mem_compl_iff,mem_singleton_iff]
  grind

variable [StandardBorelSpace E] [SecondCountableTopology E]
    [OpensMeasurableSpace E] [Nonempty E]

omit [Nonempty E] in
theorem exposed_graph : MeasurableSet {p : Config E × E | p.2 ∈ exposed p.1} := by
  exact (point_exists (P := fun p : (Config E × E) × E => p.1.2 ∈ inner p.2)
    measurable_fst (measurableSet_lt (measurable_fst.snd.dist measurable_snd)
      measurable_const)).compl

theorem erased_meas : Measurable a.erased :=
  variable_cut (A := fun x => exposed (a.active x)) measurable_id
    (exposed_graph.preimage ((a.active_meas.comp measurable_fst).prodMk measurable_snd))

theorem describe_meas : Measurable a.describe :=
  a.active_meas.prodMk (core_meas.prodMk a.erased_meas)

theorem mem_decompose {x : Config E} {p : E} :
    p ∈ x.pts ↔ p ∈ (a.erased x).pts ∨
      ∃ c ∈ (a.active x).pts, p = a.holder (x,c) := by
  constructor
  · intro hp
    by_cases h : ∃ c ∈ (a.active x).pts, p ∈ inner c
    · obtain ⟨c,hc,hp'⟩ := h
      right
      refine ⟨c,hc,?_⟩
      have hm : p ∈ x.pts ∩ guard c := ⟨hp,small hp'⟩
      rw [(a.holder_occupied hc).2.2] at hm
      exact hm
    exact Or.inl ⟨hp,h⟩
  · rintro (h|⟨c,hc,rfl⟩)
    · exact h.1
    exact C.occupant_mem (a.holder_occupied hc)

variable (o : E)
def key (i : ℕ) (q : Data E) : Label E := (q.2.1,numbered o q.1 i)
def read (i : ℕ) (x : Config E) : E := a.holder (x,numbered o (a.active x) i)
def plentiful : Set (Config E) := {x | (a.active x).pts.Infinite}

theorem key_meas (i : ℕ) : Measurable (key o i) :=
  measurable_snd.fst.prodMk ((numbered_meas o).comp (measurable_fst.prodMk measurable_const))

theorem read_meas (i : ℕ) : Measurable (a.read o i) :=
  a.holder_meas.comp (measurable_id.prodMk
    ((numbered_meas o).comp (a.active_meas.prodMk measurable_const)))

theorem plentiful_meas : MeasurableSet a.plentiful :=
  infinite_meas.preimage a.active_meas

theorem occ (i : ℕ) {x : Config E} (hx : x ∈ a.plentiful) :
    C.occupied x.pts (numbered o (a.active x) i) (a.read o i x) :=
  a.holder_occupied (numbered_good o hx i).1

theorem identify (x : Config E) (_hx : x ∈ a.plentiful)
    (y : Config E) (_hy : y ∈ a.plentiful) (he : a.describe x = a.describe y)
    (same : ∀ i, a.read o i x = a.read o i y) : x = y := by
  have eq : a.active x = a.active y := congrArg Prod.fst he
  have hh : a.erased x = a.erased y := congrArg (fun p => p.2.2) he
  ext z
  rw [a.mem_decompose (x := x),a.mem_decompose (x := y),hh,← eq]
  apply or_congr Iff.rfl
  apply exists_congr
  intro c
  apply and_congr_right
  intro hc
  have e := same (position o (a.active x) c)
  unfold read at e
  rw [← eq,numbered_of_mem o hc] at e
  rw [e]

end Candidates.Realized
end UniversalPoisson.Sites
