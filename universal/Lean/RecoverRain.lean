module

public import RainSimple

@[expose] public section

/-! # Rational projections determine the full space-time configuration almost surely -/
open MeasureTheory Function Set Filter ProbabilityTheory Bornology
open scoped Classical NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Rain
open Config UniversalPoisson.Tree UniversalPoisson.Tree.Forest

open Metric

variable {E : Type*} [MetricSpace E] [MeasurableSpace E]
  {ρ : Measure (Config (E × ℝ))} {η : Measure E} {P : ℝ≥0 → Measure (Config E)}


def SimpleTimes (x : Config (E × ℝ)) : Prop :=
  (∀ z ∈ x.pts, 0 < z.2) ∧
    ∀ u v, Disjoint (projection (tick u) x).pts
      (slab (tick u).val (tick v).val x).pts

def samplePath (x : Config (E × ℝ)) : ℚ → Config E := fun u => projection (tick u) x

theorem samplePath_meas : Measurable (samplePath (E := E)) :=
  Measurable.of_eval fun _ => slab_meas _ _

omit [MeasurableSpace E] in
theorem SimpleTimes.order {x y : Config (E × ℝ)} (hx : SimpleTimes x)
    (e : samplePath x = samplePath y) {z : E} {s t : ℝ}
    (hs : (z,s) ∈ x.pts) (ht : (z,t) ∈ y.pts) (p : 0 < t) : s ≤ t := by
  by_contra! a
  obtain ⟨u,hu,lu⟩ := ticks_dense p.le a
  obtain ⟨v,lv,_⟩ := ticks_dense (p.trans a).le (lt_add_one s)
  have h : z ∈ (samplePath y u).pts := ⟨t,⟨by simpa using p,hu.le⟩,ht⟩
  rw [← e] at h
  exact disjoint_left.mp (hx.2 u v) h ⟨s,⟨lu,lv.le⟩,hs⟩

omit [MeasurableSpace E] in
theorem SimpleTimes.subset {x y : Config (E × ℝ)} (hx : SimpleTimes x) (hy : SimpleTimes y)
    (e : samplePath x = samplePath y) : x.pts ⊆ y.pts := by
  rintro ⟨z,t⟩ ht
  have a : 0 < t := hx.1 _ ht
  obtain ⟨u,hu,_⟩ := ticks_dense a.le (lt_add_one t)
  have h : z ∈ (samplePath x u).pts := ⟨t,⟨by simpa using a,hu.le⟩,ht⟩
  rw [e] at h
  obtain ⟨s,_,hs⟩ := h
  have b : t = s := le_antisymm (hx.order e ht hs (hy.1 _ hs)) (hy.order e.symm hs ht a)
  rwa [b]

variable [BorelSpace E] [SecondCountableTopology E] [StandardBorelSpace E] [Nonempty E]
  [NullSingletonClass η]

theorem simple_times (q : Poisson (base η) 1 ρ) (hp : ∀ r, 0 < r → Poisson η r (P r)) :
    ∀ᵐ x ∂ρ, SimpleTimes x :=
  (times_positive q).and (ae_all_iff.mpr fun u => ae_all_iff.mpr fun v =>
    slab_separated q hp (tick u) (tick v))

theorem ticks_iso (q : Poisson (base η) 1 ρ) (hp : ∀ r, 0 < r → Poisson η r (P r)) :
    IsoAt ρ (ρ.map samplePath) samplePath := by
  have := q.prob
  refine ⟨⟨samplePath_meas,rfl⟩,decode_when_inj samplePath_meas (simple_times q hp) ?_⟩
  intro x hx y hy e
  exact Config.ext (Set.Subset.antisymm (hx.subset hy e) (hy.subset hx e.symm))

def rationals (p : History E) (u : ℚ) : Config E := p (tick u)

omit [BorelSpace E] [SecondCountableTopology E] [StandardBorelSpace E] [Nonempty E] in
theorem rationals_meas : Measurable (rationals (E := E)) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

end UniversalPoisson.Rain
