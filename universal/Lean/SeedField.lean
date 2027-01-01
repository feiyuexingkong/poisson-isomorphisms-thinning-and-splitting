module

public import IsoTools
public import ForestCounts

@[expose] public section

/-!
# Reversible arrays of seeds

We give every site an entire sequence of records. Coordinates that
are not used survive unchanged. Conditional on the choice of active
coordinates they form an independent auxiliary field.
-/
open MeasureTheory Set Function Filter ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
namespace UniversalPoisson.Tree
open Forest Codes

variable {I X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem every_coord [Countable I] {μ : Measure X} {ν : Measure Y}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : X → Y} (h : IsoAt μ ν f) :
    IsoAt (Measure.infinitePi fun _ : I => μ) (Measure.infinitePi fun _ : I => ν)
      (fun x i => f (x i)) := by
  obtain ⟨d,md,hd⟩ := h.inverse
  refine ⟨⟨Measurable.of_eval fun i => h.mp.measurable.comp (measurable_pi_apply i),?_⟩,
    fun y i => d (y i),Measurable.of_eval fun i => md.comp (measurable_pi_apply i),?_⟩
  · rw [Measure.infinitePi_map_pi _ (f := fun _ => f) (fun _ => h.mp.measurable)]
    simp only [h.mp.map_eq]
  · have e (i : I) : ∀ᵐ x ∂Measure.infinitePi (fun _ : I => μ), d (f (x i)) = x i :=
      (measurePreserving_eval_infinitePi (fun _ : I => μ) i).quasiMeasurePreserving.ae hd
    filter_upwards [ae_all_iff.mpr e] with x hx
    exact funext hx

def zipSeeds (p : (I → ℝ) × (I → ℝ)) (i : I) : ℝ × ℝ := (p.1 i,p.2 i)

theorem zip_meas : Measurable (zipSeeds (I := I)) :=
  Measurable.of_eval fun i => ((measurable_pi_apply i).comp measurable_fst).prodMk
    ((measurable_pi_apply i).comp measurable_snd)

theorem zip_iso (I : Type*) :
    IsoAt ((seeds I).prod (seeds I)) (Measure.infinitePi fun _ : I => unitLaw.prod unitLaw)
      zipSeeds := by
  refine ⟨⟨zip_meas,Measure.infinitePi_prod_infinitePi _⟩,fun x =>
    (fun i => (x i).1,fun i => (x i).2),?_,Eventually.of_forall fun _ => rfl⟩
  exact (Measurable.of_eval fun i => (measurable_pi_apply i).fst).prodMk
    (Measurable.of_eval fun i => (measurable_pi_apply i).snd)

open scoped Classical in
theorem combine_seeds (S : Set I) :
    MeasurePreserving (fun p : (I → ℝ) × (I → ℝ) =>
      fun i => if i ∈ S then p.1 i else p.2 i)
      ((seeds I).prod (seeds I)) (seeds I) := by
  let f (i : I) : ℝ × ℝ → ℝ := if i ∈ S then Prod.fst else Prod.snd
  have h (i : I) : MeasurePreserving (f i) (unitLaw.prod unitLaw) unitLaw := by
    unfold f
    split
    · exact measurePreserving_fst
    · exact measurePreserving_snd
  let m := Measure.infinitePi fun _ : I => unitLaw.prod unitLaw
  let g := fun z : I → ℝ × ℝ => fun i => f i (z i)
  have hg : MeasurePreserving g m (seeds I) := by
    refine ⟨Measurable.of_eval fun i => (h i).measurable.comp (measurable_pi_apply i),?_⟩
    unfold m g
    rw [Measure.infinitePi_map_pi _ (fun i => (h i).measurable)]
    simp only [fun i => (h i).map_eq,seeds]
  have eq : (fun p : (I → ℝ) × (I → ℝ) =>
      fun i => if i ∈ S then p.1 i else p.2 i) = g ∘ zipSeeds := by
    funext p i
    simp only [comp_apply,g,f,zipSeeds]
    split <;> rfl
  rw [eq]
  exact hg.comp (zip_iso I).mp

def restrictBoth (S : Set I) (w : I → ℝ) : (S → ℝ) × (↥(Sᶜ : Set I) → ℝ) :=
  (fun i => w i,fun i => w i)

theorem split_iso (S : Set I) :
    IsoAt (seeds I) ((seeds S).prod (seeds (↥(Sᶜ : Set I)))) (restrictBoth S) := by
  classical
  have hl : MeasurePreserving (fun x : I → ℝ => fun i : S => x i) (seeds I) (seeds S) :=
    seeds_projection Subtype.val_injective
  have hr : MeasurePreserving (fun x : I → ℝ => fun i : ↥(Sᶜ : Set I) => x i)
      (seeds I) (seeds (↥(Sᶜ : Set I))) := seeds_projection Subtype.val_injective
  have m : Measurable (restrictBoth S) := hl.measurable.prodMk hr.measurable
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ => ℝ) (fun i => i ∈ S)
  refine ⟨⟨m,?_⟩,e.symm,e.symm.measurable,Eventually.of_forall fun x => e.symm_apply_apply x⟩
  let v := fun p : (I → ℝ) × (I → ℝ) => fun i => if i ∈ S then p.1 i else p.2 i
  have hp : MeasurePreserving v ((seeds I).prod (seeds I)) (seeds I) := combine_seeds S
  have eq : restrictBoth S ∘ v = Prod.map (fun x : I → ℝ => fun i : S => x i)
      (fun x : I → ℝ => fun i : ↥(Sᶜ : Set I) => x i) := by
    funext p
    apply Prod.ext
    · funext i
      exact ite_eq_left i.property
    · funext i
      exact ite_eq_right i.property
  exact (show (seeds I).map (restrictBoth S) =
    ((seeds I).prod (seeds I)).map (restrictBoth S ∘ v) by
      rw [← Measure.map_map m hp.measurable,hp.map_eq]).trans
        (by rw [eq]; exact (hl.prod hr).map_eq)


theorem with_passive {μ : Measure X} [IsProbabilityMeasure μ] (S : Set I)
    (F : X × (I → ℝ) → I → ℝ) {f : X × (S → ℝ) → S → ℝ}
    (h : IsoAt (μ.prod (seeds S)) (seeds S) f)
    (active : ∀ x (i : S), F x i = f (x.1,fun j => x.2 j) i)
    (passive : ∀ x (i : I), i ∉ S → F x i = x.2 i) :
    IsoAt (μ.prod (seeds I)) (seeds I) F := by
  classical
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ => ℝ) (fun i => i ∈ S)
  let R := seeds (↥(Sᶜ : Set I))
  have e0 : MeasurePreserving e (seeds I) ((seeds S).prod R) := (split_iso S).mp
  have q := (IsoAt.of_equiv (MeasurePreserving.symm e e0)).comp
    ((h.prod (IsoAt.identity R)).comp
      ((IsoAt.unassoc μ (seeds S) R).comp ((IsoAt.identity μ).prod (split_iso S))))
  convert q using 1
  funext x
  apply e.injective
  rw [comp_apply,MeasurableEquiv.apply_symm_apply]
  exact Prod.ext (funext fun i => active x i) (funext fun i => passive x i i.property)

end UniversalPoisson.Tree
