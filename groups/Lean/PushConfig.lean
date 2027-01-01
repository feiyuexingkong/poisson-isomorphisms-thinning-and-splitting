module

public import PointTransfer

@[expose] public section

/-!
# Homeomorphisms and rooted configurations

Volume-preserving homeomorphisms act on the Poisson probability space.
Recentering by a varying location is jointly measurable and preserves
the product of Haar measure and the process law.
-/

open MeasureTheory MeasurableSpace Set Filter Function TopologicalSpace
open scoped ENNReal Topology

noncomputable section
namespace PoissonGroups
namespace Config

variable {S : Type*} [TopologicalSpace S]

def push (e : S ≃ₜ S) (X : Config S) : Config S where
  pts := e '' X.pts
  finite K h := ((X.finite (e ⁻¹' K) (e.isCompact_preimage.mpr h)).image e).subset (by
    rintro y ⟨⟨x,hx,rfl⟩,hy⟩
    exact ⟨x,⟨hx,hy⟩,rfl⟩)

lemma bounded.pre (e : S ≃ₜ S) {D : Set S} (hd : bounded D) : bounded (e ⁻¹' D) := by
  obtain ⟨K,hK,sub⟩ := hd
  exact ⟨_,e.isCompact_preimage.mpr hK,preimage_mono sub⟩

lemma push_void (e : S ≃ₜ S) (D : Set S) : push e ⁻¹' miss D = miss (e ⁻¹' D) := by
  ext X
  simp [push,miss]

lemma push_put (e : S ≃ₜ S) (z : S) (X : Config S) :
    push e (put z X) = put (e z) (push e X) := by
  exact Config.ext image_insert_eq

variable [MeasurableSpace S] [BorelSpace S] {η : Measure S} {μ : Measure (Config S)} {a : ℝ}

lemma measurable_push (e : S ≃ₜ S) : Measurable (push e) := by
  apply measurable_generateFrom (s := generators S)
  rintro _ ⟨U,hu,bu,rfl⟩
  rw [push_void]
  exact miss_meas (hu.preimage e.continuous.measurable) (bu.pre e)

lemma Poisson.mp (hm : Poisson η a μ) {e : S ≃ₜ S} (he : MeasurePreserving e η η) :
    MeasurePreserving (push e) μ μ := by
  refine ⟨measurable_push e,Poisson.unique ?_ hm⟩
  refine ⟨(Measure.isProbabilityMeasure_map_iff (measurable_push e).aemeasurable).mpr
    hm.probability,?_⟩
  intro U hu bu
  rw [Measure.map_apply (measurable_push e) (miss_meas hu bu),push_void,
    hm.void _ (hu.preimage he.measurable) (bu.pre e),he.measureReal_preimage hu.nullMeasurableSet]

variable [Group S] [IsTopologicalGroup S]

omit [MeasurableSpace S] [BorelSpace S] in
lemma translate_eq (z : S) : translate z = push (Homeomorph.mulLeft z) := by
  funext X
  apply Config.ext
  ext y
  constructor
  · exact fun h => ⟨z⁻¹*y,h,mul_inv_cancel_left z y⟩
  rintro ⟨x,hx,rfl⟩
  change z⁻¹ * (z*x) ∈ X.pts
  rwa [inv_mul_cancel_left]

variable [SecondCountableTopology S] [T2Space S] [SigmaCompactSpace S] [StandardBorelSpace S]

lemma measurable_translate : Measurable (fun p : S × Config S => translate p.1 p.2) := by
  apply measurable_generateFrom (s := generators S)
  rintro _ ⟨U,hu,_,rfl⟩
  have e : (fun p : S × Config S => translate p.1 p.2) ⁻¹' miss U =
      {p : S × Config S | ∀ z ∈ p.2.pts, p.1 * z ∉ U} := by
    ext p
    simp only [mem_preimage,translate_eq,miss,mem_ofPred_eq,push,forall_mem_image]
    rfl
  rw [e]
  exact test_all (f := (· * ·)) (measurable_fst.mul measurable_snd) hu

def shift (p : S × Config S) := (p.1,translate p.1 p.2)

lemma Poisson.shift_mp [η.IsHaarMeasure] (hm : Poisson η a μ) :
    MeasurePreserving shift (η.prod μ) (η.prod μ) := by
  have := hm.probability
  have me : Measurable (shift (S := S)) := measurable_fst.prodMk measurable_translate
  refine ⟨me,?_⟩
  ext D md
  rw [Measure.map_apply me md,Measure.prod_apply (me md),Measure.prod_apply md]
  refine lintegral_congr fun z => ?_
  have mp : MeasurePreserving (translate z) μ μ := by
    rw [translate_eq]
    exact hm.mp (e := Homeomorph.mulLeft z) (measurePreserving_mul_left η z)
  exact mp.measure_preimage (md.preimage measurable_prodMk_left).nullMeasurableSet

end Config
end PoissonGroups
