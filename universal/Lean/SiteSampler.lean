module

public import RigidMotion
public import FrameRecord

@[expose] public section

/-! # Reversible samples with no dependence on a global coordinate system -/
open MeasureTheory MeasurableSpace Set Function ProbabilityTheory
open scoped ENNReal
noncomputable section
namespace UniversalPoisson.Codes

variable {T E : Type*} [MeasurableSpace T] [MetricSpace E] [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] {η : Measure E} [SFinite η] [NullSingletonClass η]
    {A : T → Set E}

namespace Cells

omit [StandardBorelSpace E] [Nonempty E] [SFinite η] [NullSingletonClass η] in
theorem equiv_measure {D : Set E} (_h : Cells η A) (t : T) (g : E ≃ᵢ E)
    (p : MeasurePreserving g η η) (m : MeasurableSet D) (e : g ⁻¹' D = A t) :
    (normalized η (A t)).map g = normalized η D := by
  rw [normalized,normalized,← e,Measure.map_smul _ p.measurable.aemeasurable,
    p.measure_preimage m.nullMeasurableSet,(p.restrict_preimage m).map_eq]

omit [MetricSpace E] in
theorem sample_eq (h : Cells η A) {s t : T} (e : A s = A t) (u : ℝ) :
    h.code.sample s u = h.code.sample t u := by
  let emb := measurableEmbedding_embeddingReal E
  have a : (h.kernel.map (embeddingReal E)) s = (h.kernel.map (embeddingReal E)) t := by
    rw [Kernel.map_apply _ emb.measurable,Kernel.map_apply _ emb.measurable]
    exact congrArg (Measure.map (embeddingReal E)) (show h.kernel s = h.kernel t from
      congrArg (normalized η) e)
  change emb.invFun (quantile (h.kernel.map (embeddingReal E) s) u) =
    emb.invFun (quantile (h.kernel.map (embeddingReal E) t) u)
  rw [a]

end Cells

variable {d : ℕ}

structure Situated (A : T → Set (Space d)) where
  cells : Cells volume A
  coord : T → Space d ≃ᵢ Space d
  forward : Measurable (fun p : T × Space d => coord p.1 p.2)
  reverse : Measurable (fun p : T × Space d => (coord p.1).symm p.2)

namespace Situated

variable {B : T → Set (Space d)} (o : Situated B)

def usingLabel {L : Type*} [MeasurableSpace L] [StandardBorelSpace L]
    (h : Cells volume B) {l : T → L} (m : Measurable l)
    (g : L → Space d ≃ᵢ Space d) (mg : Measurable (fun z : L × Space d => g z.1 z.2)) :
    Situated B :=
  ⟨h,fun t => g (l t),mg.comp ((m.comp measurable_fst).prodMk measurable_snd),
    (Frames.inverse_meas (f := g) mg).comp ((m.comp measurable_fst).prodMk measurable_snd)⟩

theorem carry_measurable : Measurable (uncurry fun t => Config.carry (o.coord t)) :=
  Config.carry_meas (x := fun z : T × Process d => z.2)
    (g := fun z : T × Process d => o.coord z.1)
    (o.forward.comp (measurable_fst.fst.prodMk measurable_snd)) measurable_snd

theorem carry_injective (t : T) : Injective (Config.carry (o.coord t)) :=
  (show LeftInverse (Config.carry (o.coord t).symm) (Config.carry (o.coord t))
    from Config.carry_symm _).injective

def domain (t : T) := (o.coord t).symm ⁻¹' B t

theorem rel : Cells volume o.domain where
  graph := o.cells.graph.preimage (measurable_fst.prodMk o.reverse)
  pos t := by
    rw [domain,(Config.volume_iso _).measure_preimage (o.cells.cell t).nullMeasurableSet]
    exact o.cells.pos t
  finite t := by
    rw [domain,(Config.volume_iso _).measure_preimage (o.cells.cell t).nullMeasurableSet]
    exact o.cells.finite t

theorem back (t : T) : (o.coord t) ⁻¹' o.domain t = B t := by
  ext x
  simp [domain]

theorem transport (t : T) :
    (normalized volume (B t)).map (o.coord t) = normalized volume (o.domain t) :=
  o.cells.equiv_measure t _ (Config.volume_iso _) (o.rel.cell t) (o.back t)

variable [NeZero d]

def code : Code T (Space d) (fun t => normalized volume (B t)) := by
  let c := o.rel.code
  refine ⟨fun t u => (o.coord t).symm (c.sample t u),fun t x => c.encode t (o.coord t x),
    o.reverse.comp (measurable_fst.prodMk c.ms),c.me.comp (measurable_fst.prodMk o.forward),?_,?_⟩
  · intro t
    have m1 : Measurable (o.coord t) := (o.coord t).continuous.measurable
    have m2 : Measurable (o.coord t).symm := (o.coord t).symm.continuous.measurable
    change unitLaw.map ((o.coord t).symm ∘ c.sample t) = _
    rw [← Measure.map_map m2 (c.sample_meas t),c.law,← o.transport t,Measure.map_map m2 m1]
    rw [show (⇑(o.coord t).symm ∘ o.coord t) = id from funext (o.coord t).symm_apply_apply,
      Measure.map_id]
  · intro t
    filter_upwards [c.seed t] with u hu
    rwa [IsometryEquiv.apply_symm_apply]

theorem common {s t : T} (h : o.domain s = o.domain t) (u : ℝ) :
    o.coord s (o.code.sample s u) = o.coord t (o.code.sample t u) := by
  change o.coord s ((o.coord s).symm (o.rel.code.sample s u)) =
    o.coord t ((o.coord t).symm (o.rel.code.sample t u))
  rw [IsometryEquiv.apply_symm_apply,IsometryEquiv.apply_symm_apply,o.rel.sample_eq h]

end Situated
end UniversalPoisson.Codes
