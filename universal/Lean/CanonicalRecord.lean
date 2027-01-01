module

public import PackObservation

@[expose] public section

/-!
# Records selected by the joint distribution alone

Use a single disintegration on the space of probability laws. This
prevents an arbitrary version of a conditional kernel from depending
on remote data in a descriptor of a spatial cell.
-/
open MeasureTheory Set Function Filter ProbabilityTheory
open scoped ENNReal ProbabilityTheory
noncomputable section
namespace UniversalPoisson.Codes

variable {T X : Type*} [MeasurableSpace T] [MeasurableSpace X]

def graphAt (f : T × Stream → X) (t : T) (w : Stream) := (f (t,w),w)

theorem graphAt_meas {f : T × Stream → X} (m : Measurable f) :
    Measurable (uncurry (graphAt f)) := m.prodMk measurable_snd

def profile {f : T × Stream → X} (m : Measurable f) (t : T) :=
  shape streamLaw (graphAt_meas m) t

def recorder (X : Type*) [MeasurableSpace X] [StandardBorelSpace X] :=
  kernelCode (withSpare (probabilityKernel (X × Stream)).condKernel)

def chooseWord (X : Type*) [MeasurableSpace X] [StandardBorelSpace X]
    (a : LawsOf (X × Stream)) (p : X × ℝ) := (recorder X).sample (a,p.1) p.2

variable {f : T × Stream → X} (m : Measurable f)

theorem chooseWord_meas [StandardBorelSpace X] : Measurable (uncurry (chooseWord X)) :=
  (recorder X).ms.comp
    ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd)

theorem profile_meas : Measurable (profile m) :=
  shape_meas streamLaw (graphAt f) (graphAt_meas m)

theorem profile_fst (t : T) :
    ((probabilityKernel (X × Stream)).fst (profile m t)) = observed f t := by
  rw [Kernel.fst_apply]
  change (streamLaw.map (graphAt f t)).map Prod.fst = _
  have ml : Measurable (graphAt f t) := (graphAt_meas m).comp measurable_prodMk_left
  rw [Measure.map_map measurable_fst ml]
  rfl

variable [StandardBorelSpace X]

theorem chooseWord_joint (t : T) :
    ((observed f t).prod unitLaw).map (fun p => (p.1,chooseWord X (profile m t) p)) =
      (streamLaw.prod unitLaw).map (fun p => (f (t,p.1),p)) := by
  have ml : Measurable (graphAt f t) := (graphAt_meas m).comp measurable_prodMk_left
  have mr : Measurable (fun p : (X × Stream) × ℝ => (p.1.1,p.1.2,p.2)) :=
    measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)
  rw [← profile_fst m]
  refine (restore_joint (probabilityKernel (X × Stream)) (recorder X) (profile m t)).trans ?_
  have a : MeasurePreserving (graphAt f t) streamLaw
      (probabilityKernel (X × Stream) (profile m t)) := ⟨ml,rfl⟩
  have u := a.prod (MeasurePreserving.id unitLaw)
  rw [← u.map_eq,Measure.map_map mr u.measurable]
  rfl

def issue (X : Type*) [MeasurableSpace X] [StandardBorelSpace X]
    (a : LawsOf (X × Stream)) (p : X × ℝ) :=
  splitCode.encode () (chooseWord X a p)

def canonical (m : Measurable f) : Record f := by
  let E := fun z : T × X × ℝ => chooseWord X (profile m z.1) z.2
  let B := fun z : T × ℝ => (recorder X).encode
    (profile m z.1,f (z.1,word z.2)) (splitCode.sample () z.2)
  have me : Measurable E :=
    chooseWord_meas.comp (((profile_meas m).comp measurable_fst).prodMk measurable_snd)
  have mb : Measurable B := (recorder X).me.comp
    ((((profile_meas m).comp measurable_fst).prodMk
      (m.comp (measurable_fst.prodMk (word_meas.comp measurable_snd)))).prodMk
      ((splitCode.sample_meas ()).comp measurable_snd))
  have ma' (t : T) : Measurable (chooseWord X (profile m t)) := me.comp measurable_prodMk_left
  have back (t : T) : ((observed f t).prod unitLaw).map (chooseWord X (profile m t)) =
      streamLaw.prod unitLaw := by
    have h := congrArg (Measure.map Prod.snd) (chooseWord_joint m t)
    have md : Measurable (fun p : Stream × ℝ => (f (t,p.1),p)) :=
      (m.comp (measurable_const.prodMk measurable_fst)).prodMk measurable_id
    rw [Measure.map_map measurable_snd (measurable_fst.prodMk (ma' t)),
      Measure.map_map measurable_snd md] at h
    exact h.trans Measure.map_id
  refine ⟨fun p => issue X (profile m p.1) p.2,B,(splitCode.encode_meas ()).comp me,mb,?_,?_⟩
  · intro t
    change ((observed f t).prod unitLaw).map (splitCode.encode () ∘ chooseWord X (profile m t)) = _
    rw [← Measure.map_map (splitCode.encode_meas ()) (ma' t),back,
      splitCode.uniform]
  intro t
  let μ := (observed f t).prod unitLaw
  let A := fun p : X × ℝ => (p.1,chooseWord X (profile m t) p)
  have ma : Measurable A := measurable_fst.prodMk (me.comp measurable_prodMk_left)
  have hs : ∀ᵐ z ∂μ.map A, f (t,z.2.1) = z.1 := by
    rw [show μ.map A = _ from chooseWord_joint m t]
    refine (ae_map_iff ((m.comp (measurable_const.prodMk measurable_fst)).prodMk
      measurable_id).aemeasurable (measurableSet_eq_fun
      (m.comp (measurable_const.prodMk measurable_snd.fst)) measurable_fst)).mpr ?_
    exact Eventually.of_forall (fun _ => rfl)
  have hu : ∀ᵐ p ∂μ, (recorder X).encode (profile m t,p.1) (E (t,p)) = p.2 := by
    refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
      ((recorder X).me.comp ((measurable_const.prodMk measurable_fst).prodMk
        (me.comp measurable_prodMk_left))) measurable_snd)).mpr ?_
    exact Eventually.of_forall fun x => (recorder X).seed (profile m t,x)
  have hv : ∀ᵐ z ∂μ.map (chooseWord X (profile m t)), splitCode.sample ()
      (splitCode.encode () z) = z := by
    rw [show μ.map _ = _ from back t]
    exact splitCode.value ()
  filter_upwards [ae_of_ae_map ma.aemeasurable hs,hu,
    ae_of_ae_map (me.comp measurable_prodMk_left).aemeasurable hv] with p hp hu' hv'
  change f (t,(chooseWord X (profile m t) p).1) = p.1 at hp
  change splitCode.sample () (issue X (profile m t) p) = chooseWord X (profile m t) p at hv'
  simp only [word,B,hv',hp,true_and]
  exact hu'

end UniversalPoisson.Codes
