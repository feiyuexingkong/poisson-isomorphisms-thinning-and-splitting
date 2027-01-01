module

public import PathRecovery
public import IsoAt

@[expose] public section

/-!
# Isomorphism for an entire fixed countable hierarchy

Only local nestedness, a leaf cover and paths of unbounded volume
are needed. Common ancestors for arbitrary pairs are not required.
The same Borel map works at all positive intensities.
-/
open MeasureTheory Set Function Filter ProbabilityTheory Bornology
open scoped ENNReal NNReal Topology
noncomputable section
namespace UniversalPoisson.Tree.CellsData
open Codes Config

variable {T E I : Type*} [MeasurableSpace T] [MetricSpace E] [MeasurableSpace E]
    [StandardBorelSpace E] [SecondCountableTopology E] [OpensMeasurableSpace E] [Nonempty E]
    {η : Measure E} [SFinite η] [NullSingletonClass η] {A : T → Set E}
    (d : CellsData η A) {t : I → T} {l : I → ℕ}

structure Hierarchy (d : CellsData η A) (t : I → T) (l : I → ℕ) : Prop where
  nested : d.Nested t l
  cover : ∀ z : E, ∃ i, t i ∈ d.leaves ∧ z ∈ A (t i)
  upper : ∀ i, ∃ (a : ℕ → I) (j : ℕ → ℕ), a 0 = i ∧ d.Path t a j

def write (t : I → T) : Config E × (I → ℝ) → (I → ℝ) :=
  Forest.allRecords (d.protocol.put ∘ t)

theorem write_meas : Measurable (d.write t) := by
  refine Measurable.of_eval fun i => ?_
  exact (d.protocol.put_at (t i)).comp (measurable_fst.prodMk
    ((measurable_pi_apply i).comp measurable_snd))

theorem counts [Countable I] {P : ℝ≥0 → Measure (Config E)}
    (hp : ∀ r, 0 < r → Poisson η r (P r)) (h : d.Hierarchy t l) :
    ∃ Z : ℝ × (I → ℝ) → (I → ℕ), Measurable Z ∧
      ∀ r : ℝ≥0, 0 < r → ∀ᵐ x ∂(P r).prod (Forest.seeds I), ∀ i,
        Z (r,d.write t x) i = count (A (t i)) x.1 := by
  choose a j ha b using h.upper
  refine ⟨fun z i => d.readCount (b i) z.1 z.2,
    Measurable.of_eval fun i => d.readCount_meas (b i),?_⟩
  intro r hr
  apply ae_all_iff.mpr
  intro i
  filter_upwards [d.recover hp h.nested (b i) hr] with x hx
  rw [ha] at hx
  exact hx

theorem hierarchy_iso [Countable I] {P : ℝ≥0 → Measure (Config E)}
    (hp : ∀ r, 0 < r → Poisson η r (P r)) (h : d.Hierarchy t l)
    {r : ℝ≥0} (hr : 0 < r) :
    IsoAt ((P r).prod (Forest.seeds I)) (Forest.seeds I) (d.write t) := by
  have := (hp r hr).prob
  obtain ⟨Z,_,hz⟩ := d.counts hp h
  have recs := d.records (hp r hr) h.nested
  refine ⟨⟨d.write_meas,recs.1⟩,decode_when_inj d.write_meas
    ((hz r hr).and recs.2) ?_⟩
  intro x hx y hy he
  have eq (i : I) : count (A (t i)) x.1 = count (A (t i)) y.1 := by
    rw [← hx.1 i,← hy.1 i,he]
  have same (i : I) : d.write t x i = d.write t y i := congrFun he i
  refine Prod.ext (Config.ext (Set.ext fun z => ?_)) (funext fun i => ?_)
  · obtain ⟨i,hi,hm⟩ := h.cover z
    have a := (hx.2 i).1
    have b := (hy.2 i).1
    unfold write at same
    rw [eq,same] at a
    have q := a.symm.trans b
    have hcut : cut (A (t i)) x.1 = cut (A (t i)) y.1 := by
      simpa only [datum,ite_eq_left hi] using congrArg Prod.fst q
    have e := congrArg (fun w : Config E => z ∈ w.pts) hcut
    simpa only [cut,mem_inter_iff,hm,and_true] using Iff.of_eq e
  · have a := (hx.2 i).2
    unfold write at same
    rw [eq,same] at a
    exact a.symm.trans (hy.2 i).2

end UniversalPoisson.Tree.CellsData
