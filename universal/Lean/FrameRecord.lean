module

public import CanonicalRecord

@[expose] public section

/-! # Recording an observation after a parameter-dependent change of coordinates -/
open MeasureTheory Set Function Filter ProbabilityTheory
open scoped ENNReal
noncomputable section
namespace UniversalPoisson.Codes

variable {T X Z : Type*} [MeasurableSpace T] [MeasurableSpace X] [MeasurableSpace Z]
    {f : T × Stream → X} (m : Measurable f) (v : T → X → Z) (mv : Measurable (uncurry v))
    (hv : ∀ t, Injective (v t))

def inFrame (v : T → X → Z) (f : T × Stream → X) (p : T × Stream) : Z := v p.1 (f p)

include m mv in
theorem inFrame_meas : Measurable (inFrame v f) := mv.comp (measurable_fst.prodMk m)

include m mv in
theorem inFrame_law (t : T) :
    MeasurePreserving (fun p : X × ℝ => (v t p.1,p.2))
      ((observed f t).prod unitLaw) ((observed (inFrame v f) t).prod unitLaw) := by
  have a : Measurable (v t) := mv.comp measurable_prodMk_left
  have h : MeasurePreserving (v t) (observed f t) (observed (inFrame v f) t) := by
    have b : Measurable (fun w => f (t,w)) := m.comp measurable_prodMk_left
    refine ⟨a,?_⟩
    rw [observed,Measure.map_map a b]
    rfl
  have : IsProbabilityMeasure (observed f t) := by
    constructor
    have b : Measurable (fun w => f (t,w)) := m.comp measurable_prodMk_left
    rw [observed,Measure.map_apply b MeasurableSet.univ,preimage_univ,measure_univ]
  exact h.prod (MeasurePreserving.id unitLaw)

variable [StandardBorelSpace Z]

def framed (m : Measurable f) (mv : Measurable (uncurry v)) (hv : ∀ t, Injective (v t)) :
    Record f := by
  let c := canonical (inFrame_meas m v mv)
  refine ⟨fun z => c.put (z.1,v z.1 z.2.1,z.2.2),c.seed,?_,c.ms,?_,?_⟩
  · exact c.mp.comp (measurable_fst.prodMk
      ((mv.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk measurable_snd.snd))
  · intro t
    have l : MeasurePreserving (fun q : Z × ℝ => c.put (t,q))
        ((observed (inFrame v f) t).prod unitLaw) unitLaw :=
      ⟨c.mp.comp measurable_prodMk_left,c.law t⟩
    exact (l.comp (inFrame_law m v mv t)).map_eq
  intro t
  filter_upwards [(inFrame_law m v mv t).quasiMeasurePreserving.ae (c.back t)] with p h
  exact ⟨hv t h.1,h.2⟩

theorem framed_eq {t s : T} {x y : X} (u : ℝ)
    (h : ∀ a, v t (f (t,a)) = v s (f (s,a))) (e : v t x = v s y) :
    (framed v m mv hv).put (t,x,u) = (framed v m mv hv).put (s,y,u) := by
  have g : profile (inFrame_meas m v mv) t = profile (inFrame_meas m v mv) s := by
    have eq : graphAt (inFrame v f) t = graphAt (inFrame v f) s :=
      funext fun a => Prod.ext (h a) rfl
    exact Subtype.ext (congrArg (Measure.map · streamLaw) eq)
  change issue Z (profile (inFrame_meas m v mv) t) (v t x,u) =
    issue Z (profile (inFrame_meas m v mv) s) (v s y,u)
  rw [g,e]

end UniversalPoisson.Codes
