module

public import Hierarchy
public import FiberIso

@[expose] public section

/-!
# Random hierarchies independent of the source

The law of the public geometry is arbitrary. No measurable choice
of ancestor paths, valid layouts or rate-specific inverses is used.
-/

open MeasureTheory Set Function Filter ProbabilityTheory Bornology
open scoped ENNReal NNReal Topology ProbabilityTheory
noncomputable section
namespace UniversalPoisson.Tree.CellsData
open Codes Config

variable {T E I H : Type*} [MeasurableSpace T] [MetricSpace E] [MeasurableSpace E]
    [StandardBorelSpace E] [SecondCountableTopology E] [OpensMeasurableSpace E] [Nonempty E]
    {η : Measure E} [SFinite η] [NullSingletonClass η] {A : T → Set E}
    (d : CellsData η A) [MeasurableSpace H] {t : H → I → T}

def recordAt (t : H → I → T) (z : H × Config E × (I → ℝ)) :=
  d.write (t z.1) z.2

theorem recordAt_meas (mt : Measurable t) : Measurable (d.recordAt t) := by
  unfold recordAt write Forest.allRecords
  apply measurable_pi_iff.mpr
  intro i
  have m : Measurable (fun z : H × Config E × (I → ℝ) => (t z.1 i,z.2.1,z.2.2 i)) :=
    ((measurable_pi_apply i).comp (mt.comp measurable_fst)).prodMk
      (measurable_snd.fst.prodMk ((measurable_pi_apply i).comp measurable_snd.snd))
  change Measurable ((uncurry d.protocol.put) ∘ (fun z : H × Config E × (I → ℝ) => (t z.1 i,z.2.1,z.2.2 i)))
  exact d.protocol.put_meas.comp m

variable [Countable I] {P : ℝ≥0 → Measure (Config E)}
    (hp : ∀ r, 0 < r → Poisson η r (P r))
    {μ : Measure H} [IsProbabilityMeasure μ] (mt : Measurable t)
    (h : ∀ᵐ w ∂μ, ∃ l, d.Hierarchy (t w) l)

include hp mt h

theorem random_iso {r : ℝ≥0} (hr : 0 < r) :
    IsoAt (μ.prod ((P r).prod (Forest.seeds I))) (μ.prod (Forest.seeds I))
      (keepFirst (d.recordAt t)) := by
  have : Nonempty (Config E) := ⟨ofCloud ∅⟩
  have := (hp r hr).prob
  apply keep_iso (d.recordAt_meas mt)
  filter_upwards [h] with w hw
  obtain ⟨l,hl⟩ := hw
  exact d.hierarchy_iso hp hl hr

theorem random_all [StandardBorelSpace H] :
    let F := keepFirst (d.recordAt t)
    ∃ G : Ioi (0 : ℝ≥0) × (H × (I → ℝ)) → H × Config E × (I → ℝ),
      Measurable G ∧ ∀ r : Ioi (0 : ℝ≥0),
      let Q := μ.prod ((P r).prod (Forest.seeds I))
      MeasurePreserving F Q (μ.prod (Forest.seeds I)) ∧
      (∀ᵐ z ∂Q, G (r,F z) = z) ∧
      (∀ᵐ w ∂μ.prod (Forest.seeds I), F (G (r,w)) = w) := by
  have : Nonempty (Config E) := ⟨ofCloud ∅⟩
  obtain ⟨w,_⟩ := h.exists
  have : Nonempty H := ⟨w⟩
  let K := familyKernel (P := fun r : Ioi (0 : ℝ≥0) => P r) measurable_subtypeVal
    (fun r => hp r r.property)
  let J := Kernel.const _ μ ×ₖ (K ×ₖ Kernel.const _ (Forest.seeds I))
  have eq (r : Ioi (0 : ℝ≥0)) : J r = μ.prod ((P r).prod (Forest.seeds I)) := by
    unfold J
    rw [Kernel.prod_apply,Kernel.prod_apply]
    rfl
  let F := keepFirst (d.recordAt t)
  have mf : Measurable F := measurable_fst.prodMk (d.recordAt_meas mt)
  have hi (r : Ioi (0 : ℝ≥0)) : IsoAt (J r) (μ.prod (Forest.seeds I)) F := by
    rw [eq]
    exact d.random_iso hp mt h r.property
  obtain ⟨G,mg,hg⟩ := joint_inverse J mf (fun r => (hi r).inverse)
  refine ⟨G,mg,fun r => ?_⟩
  have back := hg r
  rw [eq] at back
  have mp := (hi r).mp
  rw [eq] at mp
  refine ⟨mp,back,?_⟩
  rw [← mp.map_eq]
  have m : Measurable (fun w => F (G (r,w))) := mf.comp (mg.comp measurable_prodMk_left)
  apply (ae_map_iff mf.aemeasurable (measurableSet_eq_fun m measurable_id)).mpr
  exact back.mono fun _ he => congrArg F he

end UniversalPoisson.Tree.CellsData
