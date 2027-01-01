module

public import PackObservation

@[expose] public section

/-!
# Packing the extra Poisson process cell by cell

The parameter of a cell can contain its complete certified local
description. The observation may use any frame. Recovery need only
cover all points of almost every configuration, so missing cell
boundaries are permitted.
-/
open MeasureTheory Set Function Filter ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
namespace UniversalPoisson.Tree
open Config Codes

variable {E T I H Z : Type*} [MetricSpace E] [MeasurableSpace E]
    [MeasurableSpace T] [MeasurableSpace H] [MeasurableSpace Z]
    {μ : Measure (Config E)} {A : T → Set E}

structure Observations (E T Z : Type*) [MetricSpace E] [MeasurableSpace E]
    [MeasurableSpace T] [MeasurableSpace Z] (A : T → Set E) where
  view : T → Config E → Z
  measurable : Measurable (uncurry view)
  sees : ∀ t x y, view t x = view t y ↔ cut (A t) x = cut (A t) y

structure Partition (μ : Measure (Config E)) (A : T → Set E) (t : I → T) : Prop where
  sets : ∀ i, MeasurableSet (A (t i))
  disjoint : Pairwise (Disjoint on (A ∘ t))
  covers : ∀ᵐ x ∂μ, ∀ z ∈ x.pts, ∃ i, z ∈ A (t i)

namespace Observations
variable [StandardBorelSpace Z] [Nonempty Z] [IsProbabilityMeasure μ]
    (o : Observations E T Z A) {t : I → T} {η : Measure E} {r : ℝ≥0}

def collect (μ : Measure (Config E)) [IsProbabilityMeasure μ] (t : I → T) :=
  Forest.allRecords (put μ o.measurable ∘ t)

theorem collect_meas {k : H → I → T} (mk : Measurable k) :
    Measurable (fun z : H × Config E × (I → ℝ) => o.collect μ (k z.1) z.2) := by
  unfold collect Forest.allRecords
  apply measurable_pi_iff.mpr
  intro i
  have m : Measurable (fun z : H × Config E × (I → ℝ) => (k z.1 i,z.2.1,z.2.2 i)) :=
    ((measurable_pi_apply i).comp (mk.comp measurable_fst)).prodMk
      (measurable_snd.fst.prodMk ((measurable_pi_apply i).comp measurable_snd.snd))
  exact (put_meas μ _ o.measurable).comp m

theorem local_codes (h : Partition μ A t) :
    DisjointCodes μ (A ∘ t) (put μ o.measurable ∘ t) where
  cell := h.sets
  apart := h.disjoint
  meas _ := (put_meas μ _ o.measurable).comp measurable_prodMk_left
  inside i x y he u := by
    simp only [comp_apply,put,(o.sees _ _ _).mpr he]
  fresh _ := put_law μ _ o.measurable _

theorem unpack [Countable I] (t : I → T) :
    ∀ᵐ x ∂μ.prod (Forest.seeds I), ∀ i,
      (packed Z).sample (shape μ o.measurable (t i)) (o.collect μ t x i) =
        (o.view (t i) x.1,x.2 i) := by
  exact Forest.nodewise (p := fun i z =>
    (packed Z).sample (shape μ o.measurable (t i)) (put μ o.measurable (t i) z) =
      (o.view (t i) z.1,z.2)) (fun i => put_back μ _ o.measurable _)

variable [Countable I] [StandardBorelSpace E] [SecondCountableTopology E]
    [OpensMeasurableSpace E] [Nonempty E]

theorem pack_iso (P : Poisson η r μ) (h : Partition μ A t) :
    IsoAt (μ.prod (Forest.seeds I)) (Forest.seeds I) (o.collect μ t) := by
  have d := o.local_codes h
  have m : Measurable (o.collect μ t) := d.measurable
  have cover := (measurePreserving_fst (μ := μ) (ν := Forest.seeds I)).quasiMeasurePreserving.ae
    h.covers
  refine ⟨⟨m,d.iid P⟩,decode_when_inj m (cover.and (o.unpack t)) ?_⟩
  intro x hx y hy he
  have whole (i : I) : (o.view (t i) x.1,x.2 i) = (o.view (t i) y.1,y.2 i) := by
    rw [← hx.2 i,← hy.2 i,he]
  have eq (i : I) : cut (A (t i)) x.1 = cut (A (t i)) y.1 :=
    (o.sees _ _ _).mp (congrArg Prod.fst (whole i))
  refine Prod.ext (Config.ext (Set.ext fun z => ?_)) (funext fun i => congrArg Prod.snd (whole i))
  constructor
  · intro hz
    obtain ⟨i,hi⟩ := hx.1 z hz
    have hh : z ∈ (cut (A (t i)) x.1).pts := ⟨hz,hi⟩
    rw [eq] at hh
    exact hh.1
  · intro hz
    obtain ⟨i,hi⟩ := hy.1 z hz
    have hh : z ∈ (cut (A (t i)) y.1).pts := ⟨hz,hi⟩
    rw [← eq] at hh
    exact hh.1

theorem random_pack (P : Poisson η r μ) {ν : Measure H} [IsProbabilityMeasure ν]
    {k : H → I → T} (mk : Measurable k) (h : ∀ᵐ w ∂ν, Partition μ A (k w)) :
    IsoAt (ν.prod (μ.prod (Forest.seeds I))) (ν.prod (Forest.seeds I))
      (keepFirst fun z => o.collect μ (k z.1) z.2) := by
  have : Nonempty (Config E) := ⟨ofCloud ∅⟩
  exact keep_iso (o.collect_meas mk) (h.mono fun _ hw => o.pack_iso P hw)

end Observations
end UniversalPoisson.Tree
