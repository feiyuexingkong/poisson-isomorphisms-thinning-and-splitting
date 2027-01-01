module

public import IsoAt

@[expose] public section

/-!
# Composing measure isomorphisms and choosing explicit versions

A local version of the map may have arbitrary defaults. Verifying
one inverse identity under a law that is already known to be correct
is sufficient.
-/
open MeasureTheory Set Filter Function
noncomputable section
namespace UniversalPoisson.IsoAt

variable {X Y X' Y' : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace X'] [MeasurableSpace Y']
    {μ : Measure X} {ν : Measure Y} {ρ : Measure X'} {σ : Measure Y'}
    {f : X → Y} {g : X' → Y'}

theorem identity (μ : Measure X) : IsoAt μ μ id :=
  ⟨MeasurePreserving.id _,id,measurable_id,Eventually.of_forall fun _ => rfl⟩

theorem congr (h : IsoAt μ ν f) {p : X → Y} (m : Measurable p) (e : f =ᵐ[μ] p) :
    IsoAt μ ν p := by
  obtain ⟨d,md,hd⟩ := h.inverse
  refine ⟨⟨m,(Measure.map_congr e).symm.trans h.mp.map_eq⟩,d,md,?_⟩
  filter_upwards [e,hd] with x hx h'
  exact (congrArg d hx).symm.trans h'

theorem reverse_of_left [MeasurableEq Y] (h : IsoAt μ ν f) {d : Y → X} (m : Measurable d)
    (a : ∀ᵐ x ∂μ, d (f x) = x) : IsoAt ν μ d := by
  have he : ∀ᵐ y ∂ν, f (d y) = y := by
    rw [← h.mp.map_eq]
    apply (ae_map_iff h.mp.measurable.aemeasurable
      (measurableSet_eq_fun (h.mp.measurable.comp m) measurable_id)).mpr
    exact a.mono fun _ e => congrArg f e
  refine ⟨⟨m,?_⟩,f,h.mp.measurable,he⟩
  rw [← h.mp.map_eq,Measure.map_map m h.mp.measurable,
    Measure.map_congr (show d ∘ f =ᵐ[μ] id from a),Measure.map_id]

theorem prod [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ] (h : IsoAt μ ν f)
    (k : IsoAt ρ σ g) : IsoAt (μ.prod ρ) (ν.prod σ) (Prod.map f g) := by
  obtain ⟨d,md,hd⟩ := h.inverse
  obtain ⟨e,me,he⟩ := k.inverse
  refine ⟨h.mp.prod k.mp,Prod.map d e,md.prodMap me,?_⟩
  have a := (measurePreserving_fst (μ := μ) (ν := ρ)).quasiMeasurePreserving.ae hd
  have b := (measurePreserving_snd (μ := μ) (ν := ρ)).quasiMeasurePreserving.ae he
  filter_upwards [a,b] with z x y
  exact Prod.ext x y

theorem of_equiv {e : X ≃ᵐ Y} (h : MeasurePreserving e μ ν) : IsoAt μ ν e :=
  ⟨h,e.symm,e.symm.measurable,Eventually.of_forall e.symm_apply_apply⟩

theorem assoc (μ : Measure X) (ν : Measure Y) (ρ : Measure X') [SFinite ν] [SFinite ρ] :
    IsoAt ((μ.prod ν).prod ρ) (μ.prod (ν.prod ρ)) MeasurableEquiv.prodAssoc :=
  of_equiv (measurePreserving_prodAssoc μ ν ρ)

theorem unassoc (μ : Measure X) (ν : Measure Y) (ρ : Measure X') [SFinite ν] [SFinite ρ] :
    IsoAt (μ.prod (ν.prod ρ)) ((μ.prod ν).prod ρ) MeasurableEquiv.prodAssoc.symm :=
  of_equiv (MeasurePreserving.symm _ (measurePreserving_prodAssoc μ ν ρ))

theorem swap (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν] :
    IsoAt (μ.prod ν) (ν.prod μ) Prod.swap := by
  refine ⟨⟨measurable_swap,?_⟩,Prod.swap,measurable_swap,Eventually.of_forall fun _ => rfl⟩
  exact Measure.prod_swap

theorem rotate (μ : Measure X) (ν : Measure Y) (ρ : Measure X')
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] :
    IsoAt (μ.prod (ν.prod ρ)) (ν.prod (μ.prod ρ))
      (fun z => (z.2.1,z.1,z.2.2)) :=
  (assoc ν μ ρ).comp (((swap μ ν).prod (identity ρ)).comp (unassoc μ ν ρ))

end UniversalPoisson.IsoAt
