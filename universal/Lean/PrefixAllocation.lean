module

public import PoissonCalibration
public import AncestorVolumes

@[expose] public section

/-!
# A prefix allocation read from one branch record

The same infinite iid word is used for all candidate counts. Even
though the convention on repeated points may fail to be monotone,
all finite prefixes are simultaneously collision-free almost surely.
-/

open MeasureTheory Set Function ProbabilityTheory Bornology Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson
open Codes Config

section
variable {T E : Type*} [MeasurableSpace T] [MetricSpace E] [MeasurableSpace E]
    [MeasurableEq E] {K : T → Measure E} (c : Code T E K)

theorem prefix_mono (t : T) [IsProbabilityMeasure (K t)] [NullSingletonClass (K t)] :
    ∀ᵐ u ∂unitLaw, ∀ B : Set E, IsBounded B →
      Monotone (fun n : ℕ => count B (readLeaf c ((n,t),word u))) := by
  have hw : MeasurePreserving word unitLaw streamLaw := ⟨word_meas,word_law⟩
  have h (n : ℕ) : ∀ᵐ u ∂unitLaw, Injective (letters c t (word u) n) := by
    have hp := (letters_mp c t n).comp hw
    exact hp.quasiMeasurePreserving.ae (IIDCloud.ae_injective (K t) n)
  filter_upwards [ae_all_iff.mpr h] with u hu
  intro B hb m n hmn
  refine Set.ncard_le_ncard ?_ ((readLeaf c ((n,t),word u)).locallyFinite B hb)
  rintro z ⟨hz,hb'⟩
  obtain ⟨i,rfl⟩ := (mem_draw (hu m)).mp hz
  exact ⟨(mem_draw (hu n)).mpr ⟨Fin.castLE hmn i,rfl⟩,hb'⟩

end
namespace Tree.CellsData

variable {T E : Type*} [MeasurableSpace T] [MetricSpace E] [MeasurableSpace E]
    [StandardBorelSpace E] [SecondCountableTopology E] [OpensMeasurableSpace E] [Nonempty E]
    {η : Measure E} [SFinite η] [NullSingletonClass η] {A : T → Set E}
    (d : CellsData η A)

def descend (t : T) (j : ℕ) (u : ℝ) (n : ℕ) :=
  count (d.slots t j) (readLeaf d.sampler ((n,t),word u))

omit [SFinite η] [NullSingletonClass η] in
theorem descend_meas :
    Measurable (fun z : T × ℕ × ℝ × ℕ => d.descend z.1 z.2.1 z.2.2.1 z.2.2.2) := by
  have m : MeasurableSet {q : (ℕ × T) × E | q.2 ∈ d.slots q.1.2 q.1.1} := by
    have e : {q : (ℕ × T) × E | q.2 ∈ d.slots q.1.2 q.1.1} =
        ⋃ j : ℕ, {q | q.1.1 = j} ∩ {q | q.2 ∈ d.slots q.1.2 j} := by
      ext q
      simp
    rw [e]
    exact MeasurableSet.iUnion fun j =>
      (measurable_fst.fst (measurableSet_singleton j)).inter
        ((d.graph j).preimage (measurable_fst.snd.prodMk measurable_snd))
  apply Config.variable_count (A := fun z : T × ℕ × ℝ × ℕ => d.slots z.1 z.2.1)
  · exact (readLeaf_meas d.sampler).comp
      ((measurable_snd.snd.snd.prodMk measurable_fst).prodMk
        (word_meas.comp measurable_snd.snd.fst))
  · exact m.preimage ((measurable_fst.snd.fst.prodMk measurable_fst.fst).prodMk measurable_snd)
  · exact fun z => (d.bdd _).subset (d.sub _ _)

omit [Nonempty E] [SecondCountableTopology E] [OpensMeasurableSpace E] in
theorem descend_mono (t : T) :
    ∀ᵐ u ∂unitLaw, ∀ j, Monotone (d.descend t j u) := by
  let : IsProbabilityMeasure (normalized η (A t)) :=
    normalized_probability (d.cells.pos t) (d.cells.finite t)
  let : NullSingletonClass (normalized η (A t)) :=
    inferInstanceAs (NullSingletonClass (d.cells.kernel t))
  filter_upwards [prefix_mono d.sampler t] with u hu
  exact fun j => hu _ ((d.bdd t).subset (d.sub t j))

theorem descend_exact {t : T} (branch : t ∉ d.leaves) {x : Config E} {u : ℝ}
    (correct : d.protocol.inverseData t (count (A t) x) u = d.datum (t,cut (A t) x))
    (j : ℕ) : d.descend t j u (count (A t) x) = count (d.slots t j) x := by
  apply Eq.trans _ (cut_count (d.sub t j) x)
  have he := congrArg (fun z : Values E => z.2 j) correct
  simp only [Protocol.inverseData,datum,ite_eq_right branch] at he
  exact he

end Tree.CellsData
end UniversalPoisson
