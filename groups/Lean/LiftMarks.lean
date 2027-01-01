module

public import MarkVolume

@[expose] public section

/-!
# Poisson law of a lifted marked output

Apply the finite-dimensional product law of the input blocks. A block
factor with the required marked marginal preserves this product structure,
and a finite cover of the position window identifies its void probability.
-/

open MeasureTheory Set Function Filter TopologicalSpace IIDCloud
open UniversalPoisson.Codes FinitePoissonSplitting
open scoped ENNReal Pointwise

noncomputable section
namespace PoissonGroups
namespace Block

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [T2Space G]
  [WeaklyLocallyCompactSpace G] {B : Block G} (η : Measure G) [η.IsHaarMeasure]

theorem LocalMarks.poisson (hnd : ¬ DiscreteTopology G) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {F : B.MarkRule} (h : B.LocalMarks F)
    (law : (process (B.normalized η) (a * η.real B.H)).map F =
      process ((B.normalized η).prod unitLaw) (b * η.real B.H))
    {μ : Measure (Config G)} (hm : Config.Poisson η a μ) :
    Config.Poisson (η.prod unitLaw) b (μ.map (B.runMarks F)) := by
  have := B.countableTopology
  have := B.standard
  have := B.probability η
  have := process_probability (B.normalized η) (mul_pos ha (B.volume_pos η)).le
  have := process_probability ((B.normalized η).prod unitLaw) (mul_pos hb (B.volume_pos η)).le
  refine ⟨(Measure.isProbabilityMeasure_map_iff h.measurable.aemeasurable).mpr hm.probability,?_⟩
  rintro U mu ⟨K,hk,sub⟩
  obtain ⟨n,r,hr,cov⟩ := B.cover (hk.image continuous_fst)
  have cv (p) (hp : p ∈ U) : ∃ i y, B.atPoint (r i) y = p.1 := cov _ ⟨p,sub hp,rfl⟩
  let T (i) := avoid (B.markChart (r i) ⁻¹' U)
  have mt (i) : MeasurableSet (T i) := avoid_meas (mu.preimage (B.markChart_cont _).measurable)
  let mapF (X : Fin n → Cloud B.H) := fun i => F (X i)
  let ν := process (B.normalized η) (a * η.real B.H)
  let ρ := process ((B.normalized η).prod unitLaw) (b * η.real B.H)
  have mp : MeasurePreserving mapF (Measure.pi fun _ => ν) (Measure.pi fun _ => ρ) :=
    measurePreserving_pi (fun _ : Fin n => ν) (fun _ => ρ)
      (f := fun _ => F) (fun _ => ⟨h.meas,law⟩)
  have eq : B.runMarks F ⁻¹' Config.miss U = (mapF ∘ B.vector r) ⁻¹' univ.pi T := by
    rw [h.void cv]
    ext X
    simp only [mem_iInter,mem_preimage,mem_univ_pi]
    rfl
  rw [Measure.map_apply h.measurable (Config.miss_meas mu ⟨_,hk,sub⟩),eq,
    ← Measure.map_apply (mp.measurable.comp (B.vector_meas _)) (MeasurableSet.univ_pi mt),
    ← Measure.map_map mp.measurable (B.vector_meas _),B.vector_law η hnd ha hr hm,
    mp.map_eq,Measure.pi_pi,B.mark_void_product η hnd hb mu ⟨_,hk,sub⟩ hr cv]

end Block
end PoissonGroups
