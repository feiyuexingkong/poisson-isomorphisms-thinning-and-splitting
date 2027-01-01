module

public import MarkedField
public import WindowLaws

@[expose] public section

/-!
# Poisson laws in both coordinate systems

Reading all base charts sends the Poisson input to the independent
product. Conversely the marked field with independently marked Poisson
coordinates gives the required global marked Poisson law.
-/

open MeasureTheory MeasurableSpace Set Filter Function TopologicalSpace IIDCloud
open UniversalPoisson.Codes FinitePoissonSplitting
open scoped ENNReal Pointwise

noncomputable section
namespace PoissonGroups

namespace Block
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G]
  [SecondCountableTopology G] [WeaklyLocallyCompactSpace G]
  (B : Block G) (η : Measure G) [η.IsHaarMeasure] {a : ℝ}

lemma unroll_mp (hnd : ¬ DiscreteTopology G) (ha : 0 < a)
    {μ : Measure (Config G)} (hm : Config.Poisson η a μ) :
    MeasurePreserving B.unroll μ
      (Measure.infinitePi fun _ => process (B.normalized η) (a * η.real B.H)) := by
  have e : B.unroll ∘ B.stitch = id :=
    funext fun Y => funext fun i => B.read_stitch Y i
  refine ⟨B.unroll_meas,?_⟩
  rw [hm.unique (B.poisson η hnd ha),law,Measure.map_map B.unroll_meas B.measurable_stitch,
    e,Measure.map_id]

lemma clip_avoid (hnd : ¬ DiscreteTopology G) (ha : 0 < a) (i : G ⧸ B.H)
    {V : Set (G × ℝ)} (mv : MeasurableSet V) :
    process ((B.normalized η).prod unitLaw) (a * η.real B.H) (avoid (B.clipped i ⁻¹' V)) =
      process ((B.normalized η).prod unitLaw) (a * η.real B.H)
        (avoid (B.markChart (B.rep i) ⁻¹' V)) := by
  have := B.countableTopology
  have := B.standard
  have := B.probability η
  have := B.diffuse η hnd
  have p := (mul_pos ha (B.volume_pos η)).le
  have eq : B.clipped i ⁻¹' V =ᵐ[(B.normalized η).prod unitLaw]
      B.markChart (B.rep i) ⁻¹' V := by
    filter_upwards [measurePreserving_snd.quasiMeasurePreserving.ae clipMark_ae] with z hz
    simp only [mem_preimage,clipped,hz]
    rfl
  rw [process_avoid p (mv.preimage (B.clipped_meas _)),
    process_avoid p (mv.preimage (B.markChart_cont _).measurable),measureReal_congr eq]

theorem sew_poisson (hnd : ¬ DiscreteTopology G) (ha : 0 < a) :
    Config.Poisson (η.prod unitLaw) a
      ((Measure.infinitePi fun _ => process ((B.normalized η).prod unitLaw)
        (a * η.real B.H)).map B.sew) := by
  have := B.countableTopology
  have := B.standard
  have := B.probability η
  let M := process ((B.normalized η).prod unitLaw) (a * η.real B.H)
  have : IsProbabilityMeasure M := process_probability _ (mul_pos ha (B.volume_pos η)).le
  let P := Measure.infinitePi fun _ : G ⧸ B.H => M
  change Config.Poisson _ _ (P.map B.sew)
  refine ⟨(Measure.isProbabilityMeasure_map_iff B.sew_meas.aemeasurable).mpr
    (inferInstance : IsProbabilityMeasure P),?_⟩
  intro V mv bv
  obtain ⟨K,hk,sub⟩ := bv
  obtain ⟨n,p,hp,cov⟩ := B.cover_rep (hk.image continuous_fst)
  have r (z) (hz : z ∈ V) : ∃ i y, B.place (p i) y = z.1 :=
    cov _ ⟨z,sub hz,rfl⟩
  have hr : Injective (fun i => (QuotientGroup.mk ((B.rep ∘ p) i) : G ⧸ B.H)) := by
    intro i j h
    change B.index (B.rep (p i)) = B.index (B.rep (p j)) at h
    rwa [B.index_rep,B.index_rep,hp.eq_iff] at h
  let A (i) := avoid (B.clipped (p i) ⁻¹' V)
  have ma : MeasurableSet (univ.pi A) := MeasurableSet.univ_pi fun i =>
    avoid_meas (mv.preimage (B.clipped_meas (p i)))
  have bV : Config.bounded V := ⟨K,hk,sub⟩
  rw [Measure.map_apply B.sew_meas (Config.miss_meas mv bV),B.sew_void r,
    (mp_restrict_iid M hp).measure_preimage ma.nullMeasurableSet,Measure.pi_pi,
    B.mark_void_product η hnd ha mv bV hr r]
  exact Finset.prod_congr rfl fun i _ => B.clip_avoid η hnd ha (p i) mv

end Block
end PoissonGroups
