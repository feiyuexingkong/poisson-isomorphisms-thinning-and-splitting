module

public import LocalActions

@[expose] public section

/-!
# Point membership and small isolating windows

The tests are jointly measurable in a parameter and a configuration.
Every point admits a bounded isolating neighborhood from one fixed
countable basis, even if the point is absent from the input.
-/

open MeasureTheory MeasurableSpace Set Filter Function TopologicalSpace
open scoped ENNReal Topology

noncomputable section
namespace PoissonGroups
namespace Config

variable {S : Type*} [TopologicalSpace S] [SecondCountableTopology S] [T2Space S]

lemma isolate [WeaklyLocallyCompactSpace S] (z : S) (X : Config S) :
    ∃ D ∈ countableBasis S, bounded D ∧ z ∈ D ∧ ∀ y ∈ X.pts, y ∈ D → y = z := by
  obtain ⟨K,cp,nb⟩ := exists_compact_mem_nhds z
  let P := (X.pts ∩ K) \ {z}
  have cl : IsClosed P := ((X.finite K cp).sdiff (t := {z})).isClosed
  have nh : K ∩ Pᶜ ∈ 𝓝 z := inter_mem nb (cl.isOpen_compl.mem_nhds (by simp [P]))
  obtain ⟨D,mD,hz,sub⟩ := (isBasis_countableBasis S).mem_nhds_iff.mp nh
  refine ⟨D,mD,⟨K,cp,sub.trans inter_subset_left⟩,hz,?_⟩
  intro y hy yd
  by_contra h
  exact (sub yd).2 ⟨⟨hy,(sub yd).1⟩,h⟩

variable [MeasurableSpace S] [BorelSpace S] [StandardBorelSpace S] [SigmaCompactSpace S]

lemma test_all {K : Type*} [MeasurableSpace K] {f : K → S → S}
    (mf : Measurable (fun p : K × S => f p.1 p.2)) {U : Set S} (hu : MeasurableSet U) :
    MeasurableSet {p : K × Config S | ∀ z ∈ p.2.pts, f p.1 z ∉ U} := by
  have b (n) : bounded (compactCovering S n) :=
    ⟨_,isCompact_compactCovering S n,Subset.rfl⟩
  have e : {p : K × Config S | ∀ z ∈ p.2.pts, f p.1 z ∉ U} =
      ⋂ n, (Prod.map id (cut (b n))) ⁻¹' {p : K × IIDCloud.Cloud S | ∀ z ∈ p.2.pts, f p.1 z ∉ U} := by
    ext ⟨k,X⟩
    simp only [mem_ofPred_eq,mem_iInter,mem_preimage,Prod.map_apply,id_eq,mem_cut]
    constructor
    · exact fun h n z hz => h z hz.1
    · intro h z hz
      obtain ⟨n,hn⟩ := exists_mem_compactCovering z
      exact h n z ⟨hz,hn⟩
  rw [e]
  exact MeasurableSet.iInter fun n => (cloud_avoid_map mf hu).preimage
    (measurable_id.prodMap (measurable_cut (isCompact_compactCovering S n).measurableSet (b n)))

lemma member [Group S] [IsTopologicalGroup S] :
    MeasurableSet {p : S × Config S | p.1 ∈ p.2.pts} := by
  have h := test_all (f := fun x y : S => x⁻¹ * y)
    (measurable_fst.inv.mul measurable_snd) (measurableSet_singleton 1)
  convert h.compl using 1
  ext p
  simp [inv_mul_eq_one]

end Config
end PoissonGroups
