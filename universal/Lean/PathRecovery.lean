module

public import Cascade

@[expose] public section

/-!
# Recovery of an actual count from its realized ancestors

The same deterministic record field is used at every rate. The
ancestor choices need only diverge in volume. Conditional on a fixed
hierarchy the sole extra randomness is the independent field of seeds.
-/
open MeasureTheory Set Function Filter ProbabilityTheory Bornology
open scoped ENNReal NNReal Topology
noncomputable section
namespace UniversalPoisson.Tree.CellsData
open Codes Config

variable {T E I : Type*} [MeasurableSpace T] [MetricSpace E] [MeasurableSpace E]
    [StandardBorelSpace E] [SecondCountableTopology E] [OpensMeasurableSpace E] [Nonempty E]
    {η : Measure E} [SFinite η] [NullSingletonClass η] {A : T → Set E}
    (d : CellsData η A) {t : I → T} {a : ℕ → I} {j : ℕ → ℕ}

def readCount (p : d.Path t a j) (r : ℝ) (w : I → ℝ) : ℕ :=
  let v := fun k => η.real (A (t (a k)))
  let e := firstLarge v p.grows
  Rain.decode r (v ∘ e) (cascade (d.steps t a j w) ∘ e)

set_option maxHeartbeats 400000 in
omit [SFinite η] [NullSingletonClass η] in
theorem readCount_meas (p : d.Path t a j) :
    Measurable (fun z : ℝ × (I → ℝ) => d.readCount p z.1 z.2) := by
  let e := firstLarge (fun k => η.real (A (t (a k)))) p.grows
  have m : Measurable (fun z : ℝ × (I → ℝ) => cascade (d.steps t a j z.2) ∘ e) :=
    Measurable.of_eval fun k =>
      (measurable_pi_apply (e k)).comp (cascade_meas.comp (d.steps_meas.comp measurable_snd))
  exact Rain.decode_meas.comp (measurable_fst.prodMk (measurable_const.prodMk m))

theorem recover [Countable I] {l : I → ℕ} {P : ℝ≥0 → Measure (Config E)}
    (hp : ∀ r, 0 < r → Poisson η r (P r))
    (h : d.Nested t l) (p : d.Path t a j) {r : ℝ≥0} (hr : 0 < r) :
    let out := Forest.allRecords (d.protocol.put ∘ t)
    ∀ᵐ z ∂(P r).prod (Forest.seeds I), d.readCount p r (out z) =
      count (A (t (a 0))) z.1 := by
  let Q := fun b : ℝ => (P b.toNNReal).prod (Forest.seeds I)
  let out := Forest.allRecords (d.protocol.put ∘ t)
  let v := fun k => η.real (A (t (a k)))
  let e := firstLarge v p.grows
  let c := fun i (z : Config E × (I → ℝ)) => count (A (t i)) z.1
  let b := fun w k => cascade (d.steps t a j w) (e k)
  have law (x : ℝ) (hx : 0 < x) := hp x.toNNReal (Real.toNNReal_pos.mpr hx)
  have m : Measurable out := (d.protocol.forest (hp r hr) (d.layout h)).allRecords_meas
  have mc (i : I) : Measurable (c i) :=
    ((hp r hr).mcount _ (d.cells.cell _) (d.bdd _)).comp measurable_fst
  have common (x : ℝ) (hx : 0 < x) : (Q x).map out = Forest.seeds I :=
    (d.records (law x hx) h).1
  have marginal (x : ℝ) (hx : 0 < x) (i : I) :
      (Q x).map (c i) = poissonMeasure (x.toNNReal * (η (A (t i))).toNNReal) := by
    have mp := measurePreserving_fst (μ := P x.toNNReal) (ν := Forest.seeds I)
    rw [← (law x hx).laws _ (d.cells.cell _) (d.bdd _)]
    have hmap := Measure.map_map (μ := (P x.toNNReal).prod (Forest.seeds I)) ((law x hx).mcount (A (t i))
      (d.cells.cell _) (d.bdd _)) mp.measurable
    rw [mp.map_eq] at hmap
    exact hmap.symm
  have hq : Q r = (P r).prod (Forest.seeds I) := by simp [Q]
  change ∀ᵐ z ∂(P r).prod (Forest.seeds I), Rain.decode (r:ℝ) (v ∘ e) (b (out z)) = c (a 0) z
  rw [← hq]
  refine decoded_poisson (P := Q) (N := fun k => c (a (e k))) (F := out) (D := b)
    (v := fun k => (η (A (t (a (e k))))).toNNReal)
    (a := (η (A (t (a 0)))).toNNReal) ?_ m (mc (a 0)) (fun _ => mc _)
    ?_ (firstLarge_spec p.grows) ?_ (fun x hx => marginal x hx _) (fun x hx _ => marginal x hx _)
    ?_ ?_ (show (0:ℝ) < r from hr)
  · intro x hx
    have := (law x hx).prob
    unfold Q
    infer_instance
  · intro k n
    exact (measurable_pi_apply n).comp
      ((measurable_pi_apply (e k)).comp (cascade_meas.comp d.steps_meas))
  · exact fun x hx y hy => (common x hx).trans (common y hy).symm
  · intro x hx
    filter_upwards [d.cascade_out (law x hx) h p] with z hz
    exact fun k => hz (e k)
  · intro x hx
    have mp : MeasurePreserving out (Q x) (Forest.seeds I) := ⟨m,common x hx⟩
    filter_upwards [mp.quasiMeasurePreserving.ae
      (d.cascade_seed (t := t) (a := a) (j := j))] with z hz
    exact fun k => hz (e k)

end UniversalPoisson.Tree.CellsData
