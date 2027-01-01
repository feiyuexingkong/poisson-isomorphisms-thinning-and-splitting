module

public import KernelCode
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Mathlib.Probability.Kernel.Composition.Prod

@[expose] public section

/-!
# Reversible records for arbitrary observations

The parameter may include the node's total. A record consists of a stream
and a spare uniform. Given any observation of the stream with its correct
law, one fresh uniform suffices to restore the conditional stream and
spare. Reading the original observation and undoing that sampling recovers
both inputs. No ordering of a finite conditional fibre is required.
-/
open MeasureTheory MeasurableSpace Set Function Filter ProbabilityTheory
open scoped ENNReal ProbabilityTheory
noncomputable section
namespace UniversalPoisson.Codes

variable {T X Y : Type*} [MeasurableSpace T] [MeasurableSpace X] [MeasurableSpace Y]

def withSpare (K : Kernel T Y) : Kernel T (Y × ℝ) :=
  K ×ₖ Kernel.const T unitLaw

instance (K : Kernel T Y) [IsMarkovKernel K] : IsMarkovKernel (withSpare K) := by
  unfold withSpare
  infer_instance

theorem withSpare_apply (K : Kernel T Y) [IsMarkovKernel K] (t : T) :
    withSpare K t = (K t).prod unitLaw := by
  rw [withSpare,Kernel.prod_apply,Kernel.const_apply]

instance (K : Kernel T Y) [IsMarkovKernel K] (t : T) :
    NullSingletonClass (withSpare K t) := by
  rw [withSpare_apply]
  infer_instance

def observe (K : Kernel T Y) (f : T × Y → X) : Kernel T (X × Y) :=
  (Kernel.id ×ₖ K).map (fun z => (f z,z.2))

theorem observe_apply (K : Kernel T Y) [IsMarkovKernel K] {f : T × Y → X}
    (mf : Measurable f) (t : T) :
    observe K f t = (K t).map (fun y => (f (t,y),y)) := by
  rw [observe,Kernel.map_apply _ (mf.prodMk measurable_snd),Kernel.prod_apply,Kernel.id_apply,
    Measure.dirac_prod,Measure.map_map (mf.prodMk measurable_snd) measurable_prodMk_left]
  rfl

theorem observe_markov (K : Kernel T Y) [IsMarkovKernel K] {f : T × Y → X}
    (mf : Measurable f) : IsMarkovKernel (observe K f) := by
  constructor
  intro t
  constructor
  rw [observe_apply _ mf,Measure.map_apply
    (show Measurable (fun y => (f (t,y),y)) from
      (mf.comp measurable_prodMk_left).prodMk measurable_id) MeasurableSet.univ,
    preimage_univ,measure_univ]

theorem observe_fst (K : Kernel T Y) [IsMarkovKernel K] {f : T × Y → X}
    (mf : Measurable f) (t : T) :
    (observe K f).fst t = (K t).map (fun y => f (t,y)) := by
  rw [Kernel.fst_apply,observe_apply _ mf,Measure.map_map measurable_fst
    (show Measurable (fun y => (f (t,y),y)) from
      (mf.comp measurable_prodMk_left).prodMk measurable_id)]
  rfl

variable [StandardBorelSpace Y] [Nonempty Y] [CountableOrCountablyGenerated T X]

/-- Retain the observation and sample from its conditional distribution
times a fresh uniform. The full joint law is restored. -/
theorem restore_joint (J : Kernel T (X × Y)) [IsMarkovKernel J]
    (c : Code (T × X) (Y × ℝ) (fun z => withSpare J.condKernel z)) (t : T) :
    ((J.fst t).prod unitLaw).map (fun p => (p.1,c.sample (t,p.1) p.2)) =
      ((J t).prod unitLaw).map (fun p => (p.1.1,p.1.2,p.2)) := by
  have ml : Measurable (fun p : X × ℝ => (p.1,c.sample (t,p.1) p.2)) :=
    measurable_fst.prodMk (c.ms.comp
      ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))
  have mr : Measurable (fun p : (X × Y) × ℝ => (p.1.1,p.1.2,p.2)) :=
    measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)
  apply Measure.ext_of_lintegral
  intro g mg
  rw [lintegral_map mg ml,lintegral_map mg mr,
    lintegral_prod (fun p : X × ℝ => g (p.1,c.sample (t,p.1) p.2))
      (mg.comp ml).aemeasurable,
    lintegral_prod (fun p : (X × Y) × ℝ => g (p.1.1,p.1.2,p.2)) (mg.comp mr).aemeasurable]
  have hm : Measurable (fun z : X × Y => ∫⁻ v, g (z.1,z.2,v) ∂unitLaw) :=
    Measurable.lintegral_prod_right (mg.comp mr)
  have he := Kernel.lintegral_compProd J.fst J.condKernel t hm
  rw [J.disintegrate J.condKernel] at he
  refine Eq.trans ?_ he.symm
  apply lintegral_congr
  intro x
  have mx : Measurable (fun z : Y × ℝ => g (x,z)) :=
    mg.comp measurable_prodMk_left
  rw [← lintegral_map mx (c.sample_meas (t,x)),c.law,withSpare_apply,
    lintegral_prod _ mx.aemeasurable]


/-- Uniform randomization of the conditional fibre is reversible, even
when the observation takes a single value. The target law depends only
on K. In particular a total appearing solely in f is erased. -/
theorem reversible_observation [MeasurableEq X]
    (K : Kernel T Y) [IsMarkovKernel K] {f : T × Y → X} (mf : Measurable f) :
    ∃ (E : T × X × ℝ → Y × ℝ) (B : T × Y × ℝ → ℝ), Measurable E ∧ Measurable B ∧
      ∀ t, let μ := ((K t).map (fun y => f (t,y))).prod unitLaw
           μ.map (fun p => E (t,p)) = (K t).prod unitLaw ∧
           ∀ᵐ p ∂μ, f (t,(E (t,p)).1) = p.1 ∧ B (t,E (t,p)) = p.2 := by
  let J := observe K f
  have : IsMarkovKernel J := observe_markov K mf
  let c := kernelCode (withSpare J.condKernel)
  let E : T × X × ℝ → Y × ℝ := fun z => c.sample (z.1,z.2.1) z.2.2
  let B : T × Y × ℝ → ℝ := fun z => c.encode (z.1,f (z.1,z.2.1)) z.2
  have me : Measurable E := c.ms.comp
    ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd)
  have mb : Measurable B := c.me.comp ((measurable_fst.prodMk
    (mf.comp (measurable_fst.prodMk measurable_snd.fst))).prodMk measurable_snd)
  refine ⟨E,B,me,mb,?_⟩
  intro t
  let μ := (J.fst t).prod unitLaw
  let A := fun p : X × ℝ => (p.1,E (t,p))
  have ma : Measurable A := measurable_fst.prodMk (me.comp measurable_prodMk_left)
  let D := fun z : Y × ℝ => (f (t,z.1),z)
  have md : Measurable D :=
    (mf.comp (measurable_const.prodMk measurable_fst)).prodMk measurable_id
  have joint : μ.map A = ((K t).prod unitLaw).map D := by
    have hx : MeasurePreserving (fun y => (f (t,y),y)) (K t) (J t) :=
      ⟨(mf.comp measurable_prodMk_left).prodMk measurable_id,(observe_apply K mf t).symm⟩
    have hr : Measurable (fun p : (X × Y) × ℝ => (p.1.1,p.1.2,p.2)) :=
      measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)
    have hy := hx.prod (MeasurePreserving.id unitLaw)
    refine (restore_joint J c t).trans ?_
    rw [← hy.map_eq,Measure.map_map hr hy.measurable]
    rfl
  rw [← observe_fst K mf]
  constructor
  · have he := congrArg (Measure.map Prod.snd) joint
    rw [Measure.map_map measurable_snd ma,Measure.map_map measurable_snd md] at he
    exact he.trans Measure.map_id
  · have hs : ∀ᵐ z ∂μ.map A, f (t,z.2.1) = z.1 := by
      rw [joint]
      refine (ae_map_iff md.aemeasurable (measurableSet_eq_fun
        (mf.comp (measurable_const.prodMk measurable_snd.fst)) measurable_fst)).mpr ?_
      exact Eventually.of_forall (fun _ => rfl)
    have hu : ∀ᵐ p ∂μ, c.encode (t,p.1) (E (t,p)) = p.2 := by
      refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
        (c.me.comp ((measurable_const.prodMk measurable_fst).prodMk
          (me.comp measurable_prodMk_left))) measurable_snd)).mpr ?_
      exact Eventually.of_forall fun x => c.seed (t,x)
    filter_upwards [ae_of_ae_map ma.aemeasurable hs,hu] with p hp hp'
    change f (t,(E (t,p)).1) = p.1 at hp
    refine ⟨hp,?_⟩
    change c.encode (t,f (t,(E (t,p)).1)) (E (t,p)) = p.2
    rw [hp,hp']

end UniversalPoisson.Codes
