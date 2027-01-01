module

public import CodeKernel
public import CutDensity
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Function UniversalPoisson.Codes
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry.Cut

/-- A marked block keeps the sum of its two distinguished gaps.
The rest of the block can be arbitrary. -/
structure Marking {X : Type*} [MeasurableSpace X] (P : Measure X)
    (span : X → ℝ) (M : Type*) [MeasurableSpace M] (U : Measure M) where
  give : X → X × M
  take : X × M → X
  law : MeasurePreserving give P (P.prod U)
  mt : Measurable take
  keep : ∀ x, span (give x).1 = span x
  back : ∀ x, span (take x) = span x.1
  recover : ∀ᵐ x ∂P, take (give x) = x

namespace Marking
variable {X M : Type*} [MeasurableSpace X] [MeasurableSpace M] {P : Measure X}
variable {S : X → ℝ} {U : Measure M} (k : Marking P S M U)

lemma take_law : MeasurePreserving k.take (P.prod U) P := by
  refine ⟨k.mt,?_⟩
  have e : k.take ∘ k.give =ᵐ[P] id := k.recover
  rw [← k.law.map_eq, Measure.map_map k.mt k.law.measurable, Measure.map_congr e, Measure.map_id]

lemma reverse [MeasurableEq (X × M)] :
    ∀ᵐ y ∂P.prod U, k.give (k.take y) = y := by
  rw [← k.law.map_eq]
  apply (ae_map_iff k.law.aemeasurable
    (measurableSet_eq_fun (k.law.measurable.comp k.mt) measurable_id)).mpr
  exact k.recover.mono fun _ h => congrArg k.give h

end Marking

variable {J : Measure (ℝ × ℝ)} [IsFiniteMeasure J]

/-- Replacing a uniform coordinate by a conditional quantile. -/
lemma sample_law {K : Kernel ℝ ℝ} [IsMarkovKernel K] (h : J.fst ⊗ₘ K = J)
    (e : Code ℝ ℝ (fun t => K t)) :
    MeasurePreserving (fun q : ℝ × ℝ => (q.1, e.sample q.1 q.2)) (J.fst.prod unitLaw) J := by
  have m : Measurable (fun q : ℝ × ℝ => (q.1, e.sample q.1 q.2)) := measurable_fst.prodMk e.ms
  refine ⟨m,Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply m hs,Measure.prod_apply (m hs)]
  conv => rhs; rw [← h, Measure.compProd_apply hs]
  apply lintegral_congr
  intro t
  rw [← e.law t,Measure.map_apply (e.sample_meas t) (measurable_prodMk_left hs)]
  rfl

def seedMap (f : ℝ → ℝ → ℝ) (x : ℝ × ℝ) := (x.1, f x.1 x.2)

structure Reversible {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure X) (Q : Measure Y) where
  f : X → Y
  g : Y → X
  mp : MeasurePreserving f P Q
  mg : Measurable g
  gf : ∀ᵐ x ∂P, g (f x) = x

namespace Reversible
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure X} {Q : Measure Y} (u : Reversible P Q)

lemma rev_mp : MeasurePreserving u.g Q P := by
  refine ⟨u.mg,?_⟩
  have e : u.g ∘ u.f =ᵐ[P] id := u.gf
  refine (congrArg (Measure.map u.g) u.mp.map_eq.symm).trans ?_
  rw [Measure.map_map u.mg u.mp.measurable, Measure.map_congr e, Measure.map_id]

lemma fg [MeasurableEq Y] : ∀ᵐ y ∂Q, u.f (u.g y) = y := by
  refine Eq.mp (congrArg (fun μ => ∀ᵐ y ∂μ, u.f (u.g y) = y) u.mp.map_eq) ?_
  apply (ae_map_iff u.mp.aemeasurable
    (measurableSet_eq_fun (u.mp.measurable.comp u.mg) measurable_id)).mpr
  exact u.gf.mono fun _ h => congrArg u.f h

def move {S : X → ℝ} {T : Y → ℝ} {M : Type*} [MeasurableSpace M]
    {U : Measure M} [SFinite Q] [SFinite U]
    (a : ∀ x, T (u.f x) = S x) (b : ∀ y, S (u.g y) = T y)
    (k : Marking Q T M U) [MeasurableEq Y] :
    Marking P S M U where
  give := Prod.map u.g id ∘ k.give ∘ u.f
  take := u.g ∘ k.take ∘ Prod.map u.f id
  law := (u.rev_mp.prod (MeasurePreserving.id U)).comp (k.law.comp u.mp)
  mt := u.mg.comp (k.mt.comp (u.mp.measurable.prodMap measurable_id))
  keep x := (b _).trans ((k.keep _).trans (a x))
  back x := (b _).trans ((k.back _).trans (a x.1))
  recover := by
    have h := (k.law.comp u.mp).quasiMeasurePreserving
    have w : ∀ᵐ x ∂Q.prod U, u.f (u.g x.1) = x.1 :=
      Measure.quasiMeasurePreserving_fst.ae u.fg
    filter_upwards [u.gf,u.mp.quasiMeasurePreserving.ae k.recover,h.ae w] with x h1 h2 h3
    change u.g (k.take (u.f (u.g (k.give (u.f x)).1),(k.give (u.f x)).2)) = x
    change u.f (u.g (k.give (u.f x)).1) = (k.give (u.f x)).1 at h3
    rw [h3, Prod.mk.eta, h2,h1]

end Reversible

/-- Uniform seed plus arbitrary independent extra randomness, encoded by one seed. -/
lemma uniform_adds (P : Measure ℝ) [IsFiniteMeasure P] {M : Type*} [MeasurableSpace M]
    [StandardBorelSpace M] [Nonempty M] (U : Measure M) [IsProbabilityMeasure U] :
    Nonempty (Marking (P.prod unitLaw) Prod.fst M U) := by
  let K := Kernel.const Unit (unitLaw.prod U)
  have : ∀ t, NullSingletonClass (K t) := fun t => by simp [K]; infer_instance
  let e := kernelCode K
  have law : MeasurePreserving (e.sample ()) unitLaw (unitLaw.prod U) :=
    ⟨e.sample_meas (),e.law ()⟩
  let b := (measurePreserving_prodAssoc P unitLaw U).symm MeasurableEquiv.prodAssoc
  refine ⟨⟨fun x => ((x.1,(e.sample () x.2).1),(e.sample () x.2).2),
      fun y => (y.1.1,e.encode () (y.1.2,y.2)),
      b.comp ((MeasurePreserving.id P).prod law),?_,fun _ => rfl,fun _ => rfl,?_⟩⟩
  · exact measurable_fst.fst.prodMk
      ((e.encode_meas ()).comp (measurable_fst.snd.prodMk measurable_snd))
  · filter_upwards [Measure.quasiMeasurePreserving_snd.ae (e.seed ())] with x hx
    exact Prod.ext rfl hx

lemma seed_coord {K : Kernel ℝ ℝ} [IsMarkovKernel K] (h : J.fst ⊗ₘ K = J)
    (e : Code ℝ ℝ (fun t => K t)) :
    ∃ u : Reversible J (J.fst.prod unitLaw),
      (∀ x, (u.f x).1 = x.1) ∧ (∀ y, (u.g y).1 = y.1) := by
  have mp : MeasurePreserving (seedMap e.sample) (J.fst.prod unitLaw) J := sample_law h e
  have me : Measurable (seedMap e.encode) := measurable_fst.prodMk e.me
  have foo : ∀ᵐ x ∂J.fst.prod unitLaw, seedMap e.encode (seedMap e.sample x) = x := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
      (me.comp mp.measurable) measurable_id)).mpr
    exact Eventually.of_forall fun t => (e.seed t).mono fun _ h0 => Prod.ext rfl h0
  let u : Reversible (J.fst.prod unitLaw) J := ⟨_,_,mp,me,foo⟩
  exact ⟨⟨_,_,u.rev_mp,mp.measurable,u.fg⟩,fun _ => rfl,fun _ => rfl⟩


lemma given_span {M : Type*} [MeasurableSpace M] [StandardBorelSpace M]
    [Nonempty M] (U : Measure M) [IsProbabilityMeasure U]
    (h : J ≪ (volume : Measure ℝ).prod (volume : Measure ℝ)) :
    Nonempty (Marking J Prod.fst M U) := by
  obtain ⟨K,km,kn,law⟩ := clean_kernel h unitLaw
  obtain ⟨u,hu,gu⟩ := seed_coord law (kernelCode K)
  obtain ⟨k⟩ := uniform_adds J.fst U
  exact ⟨u.move hu gu k⟩

def span (x : ℝ × ℝ) := x.1 + x.2

/-- The sum is fixed pointwise in both directions. Pairs are recoverable
even after equipping their group with an arbitrary independent mark. -/
theorem pair_marks {P Q : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {M : Type*} [MeasurableSpace M] [StandardBorelSpace M] [Nonempty M]
    (U : Measure M) [IsProbabilityMeasure U] (p : P ≪ volume) (q : Q ≪ volume) :
    Nonempty (Marking (P.prod Q) span M U) := by
  let u : Reversible (P.prod Q) (spanAndPart P Q) :=
    ⟨fun x => (x.1+x.2,x.2),fun y => (y.1-y.2,y.2),
      ⟨by fun_prop,rfl⟩,by fun_prop,ae_of_all _ fun x => by simp⟩
  obtain ⟨k⟩ := given_span U (span_ac p q)
  exact ⟨u.move (fun x => rfl) (fun y => by simp [span,u]) k⟩

theorem mark_group {P : Measure ℝ} [IsProbabilityMeasure P]
    (p : P ≪ volume) (n : ℕ) :
    Nonempty (Marking (P.prod P) span (Fin n → ℝ) (Measure.pi fun _ => unitLaw)) :=
  pair_marks _ p p

end RenewalSymmetry.Cut
