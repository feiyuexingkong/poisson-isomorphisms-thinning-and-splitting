module

public import MarkTuple
public import PoissonExistence

@[expose] public section

/-!
# Transporting arrays of independent seeds

Equalities of laws on every relevant fiber can be used before any
subsequent measurable operation. Projection permits any injective
reindexing, including an empty index set.
-/

open MeasureTheory Set Filter Function IIDCloud EquivariantThinning.Cube
open UniversalPoisson.Codes FinitePoissonSplitting
open scoped ENNReal

noncomputable section
namespace PoissonGroups
namespace Binary

section
variable {X Y Z W : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {ρ : Measure Z}
    [SFinite ν] [SFinite ρ]

theorem fibers {f : X × Y → W} {g : X × Z → W} (mf : Measurable f) (mg : Measurable g)
    (h : ∀ᵐ x ∂μ, ν.map (fun y => f (x,y)) = ρ.map (fun z => g (x,z))) :
    (μ.prod ν).map f = (μ.prod ρ).map g := by
  ext A ma
  rw [Measure.map_apply mf ma,Measure.map_apply mg ma,Measure.prod_apply (mf ma),
    Measure.prod_apply (mg ma)]
  apply lintegral_congr_ae
  filter_upwards [h] with x hx
  exact (Measure.map_apply (mf.comp measurable_prodMk_left) ma).symm.trans
    ((congrArg (fun η : Measure W => η A) hx).trans
      (Measure.map_apply (mg.comp measurable_prodMk_left) ma))

theorem fiber_mp {f : X × Y → Z} (mf : Measurable f)
    (h : ∀ᵐ x ∂μ, ν.map (fun y => f (x,y)) = ρ) :
    MeasurePreserving (fun p => (p.1,f p)) (μ.prod ν) (μ.prod ρ) := by
  have m := measurable_fst.prodMk mf
  refine ⟨m,(fibers (μ := μ) (ρ := ρ) m measurable_id ?_).trans Measure.map_id⟩
  filter_upwards [h] with x hx
  change ν.map (Prod.mk x ∘ fun y => f (x,y)) = ρ.map (Prod.mk x)
  have mx : Measurable (fun y => f (x,y)) := mf.comp measurable_prodMk_left
  rw [← Measure.map_map measurable_prodMk_left mx,hx]

end

variable {I J : Type*}

def seeds (I : Type*) : Measure (I → ℝ) := Measure.infinitePi fun _ => unitLaw

instance : IsProbabilityMeasure (seeds I) := by unfold seeds; infer_instance

theorem seeds_projection {e : J → I} (he : Injective e) :
    MeasurePreserving (fun x : I → ℝ => x ∘ e) (seeds I) (seeds J) := by
  classical
  have m : Measurable (fun x : I → ℝ => x ∘ e) :=
    Measurable.of_eval fun i => measurable_pi_apply (e i)
  refine ⟨m,Measure.eq_infinitePi _ ?_⟩
  intro s U mu
  let B := Function.extend e U (fun _ => Set.univ)
  have be (j : J) : B (e j) = U j := he.extend_apply U _ j
  have eq : (fun x : I → ℝ => x ∘ e) ⁻¹' Set.pi (s : Set J) U =
      Set.pi (↑(s.image e) : Set I) B := by
    ext x
    simp only [mem_preimage,Set.mem_pi,Finset.mem_coe,Finset.mem_image,Function.comp_apply]
    constructor
    · rintro h _ ⟨j,hj,rfl⟩
      rw [be]
      exact h j hj
    · intro h j hj
      rw [← be]
      exact h _ ⟨j,hj,rfl⟩
  have mb : ∀ i ∈ s.image e, MeasurableSet (B i) := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    rw [be]
    exact mu j hj
  rw [Measure.map_apply m (MeasurableSet.pi s.countable_toSet mu),eq,
    seeds,Measure.infinitePi_pi _ mb,Finset.prod_image he.injOn]
  simp only [be]

lemma coords {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : I → X → Y} (h : ∀ i, MeasurePreserving (f i) μ ν) :
    MeasurePreserving (fun x : I → X => fun i => f i (x i))
      (Measure.infinitePi fun _ => μ) (Measure.infinitePi fun _ => ν) := by
  refine ⟨Measurable.of_eval fun i => (h i).measurable.comp (measurable_pi_apply i),?_⟩
  rw [Measure.infinitePi_map_pi _ (fun i => (h i).measurable)]
  simp only [fun i => (h i).map_eq]

theorem zip_mp (I : Type*) {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    MeasurePreserving (fun p : (I → X) × (I → Y) => fun i => (p.1 i,p.2 i))
      ((Measure.infinitePi fun _ => μ).prod (Measure.infinitePi fun _ => ν))
      (Measure.infinitePi fun _ => μ.prod ν) := by
  have m : Measurable (fun p : (I → X) × (I → Y) => fun i => (p.1 i,p.2 i)) :=
    Measurable.of_eval fun i => ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  refine ⟨m,?_⟩
  apply Measure.eq_infinitePi_generateFrom
    (C := fun _ => Set.image2 (· ×ˢ ·) ({s : Set X | MeasurableSet s})
      ({s : Set Y | MeasurableSet s}))
    (fun _ => generateFrom_prod) (fun _ => isPiSystem_prod)
    (fun s t ht => ?_)
  choose! u hu v hv ht using ht
  have h1 : Set.pi s t = Set.pi s (fun i => (u i) ×ˢ v i) := by grind
  have h2 : (fun p : (I → X) × (I → Y) => fun i => (p.1 i,p.2 i)) ⁻¹'
      Set.pi s (fun i => (u i) ×ˢ (v i)) = (Set.pi s u) ×ˢ (Set.pi s v) := by grind
  rw [Measure.map_apply m,h1,h2,Measure.prod_prod,Measure.infinitePi_pi _ hu,
    Measure.infinitePi_pi _ hv,← Finset.prod_mul_distrib]
  · refine Finset.prod_congr rfl fun i hi => ?_
    rw [← ht i hi,← Measure.prod_prod]
  · refine .pi s.countable_toSet fun i hi => ?_
    rw [← ht i hi]
    exact (hu i hi).prod (hv i hi)

theorem flatten (I J : Type*) :
    MeasurePreserving (fun x : I → J → ℝ => fun p : I × J => x p.1 p.2)
      (Measure.infinitePi fun _ => seeds J) (seeds (I × J)) :=
  ⟨(MeasurableEquiv.curry I J ℝ).symm.measurable,
    Measure.infinitePi_map_curry_symm (fun _ _ => unitLaw)⟩

open ProbabilityTheory in
def unpack : ℝ → ℝ × (ℕ × ℕ → ℝ) := by
  let ρ := unitLaw.prod (seeds (ℕ × ℕ))
  have : ∀ t : Unit, NullSingletonClass (Kernel.const Unit ρ t) := by
    intro t
    rw [Kernel.const_apply]
    unfold ρ
    infer_instance
  exact (kernelCode (Kernel.const Unit ρ)).sample ()

open ProbabilityTheory in
lemma unpack_mp : MeasurePreserving unpack unitLaw (unitLaw.prod (seeds (ℕ × ℕ))) := by
  let ρ := unitLaw.prod (seeds (ℕ × ℕ))
  have : ∀ t : Unit, NullSingletonClass (Kernel.const Unit ρ t) := by
    intro t
    rw [Kernel.const_apply]
    unfold ρ
    infer_instance
  let c := kernelCode (Kernel.const Unit ρ)
  exact ⟨c.sample_meas (),c.law ()⟩

abbrev Address (I : Type*) := I × ℕ × ℕ

def openSeeds (u : I → ℝ) : (I → ℝ) × (Address I → ℝ) :=
  (fun i => (unpack (u i)).1,fun p => (unpack (u p.1)).2 p.2)

theorem openSeeds_mp (I : Type*) :
    MeasurePreserving openSeeds (seeds I) ((seeds I).prod (seeds (Address I))) := by
  let ρ := seeds (ℕ × ℕ)
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ (ℕ × ℕ → ℝ) I
  have mp : MeasurePreserving e.symm ((seeds I).prod (Measure.infinitePi fun _ => ρ))
      (Measure.infinitePi fun _ : I => unitLaw.prod ρ) :=
    zip_mp I unitLaw ρ
  exact ((MeasurePreserving.id (seeds I)).prod (flatten I (ℕ × ℕ))).comp
    ((MeasurePreserving.symm _ mp).comp (coords (fun _ => unpack_mp)))

end Binary
end PoissonGroups
