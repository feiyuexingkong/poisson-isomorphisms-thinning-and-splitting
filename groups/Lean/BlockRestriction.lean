module

public import BlockPermutation
public import RigidSplit

@[expose] public section

/-!
# Restricting an almost-sure permutation of the blocks

On each source block transport the restriction of a point map to the
standard block. Equality of the fibres modulo null sets shows that the
result is measure preserving, including for maps with unbounded support.
-/

open MeasureTheory Set Filter Function TopologicalSpace IIDCloud
open scoped ENNReal
noncomputable section
namespace PoissonGroups
namespace Block

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] (B : Block G)
  {η : Measure G} [η.IsHaarMeasure] {T : G → G}

abbrev place (q : G ⧸ B.H) := B.atPoint (B.rep q)

lemma at_mp (η : Measure G) [η.IsHaarMeasure] (q : G ⧸ B.H) :
    MeasurePreserving (B.place q) (B.normalized η) ((η B.H)⁻¹ • η.restrict (B.fiber q)) := by
  have me := (B.embedding (B.rep q)).measurable
  refine ⟨me,?_⟩
  ext V hv
  rw [Measure.map_apply me hv,B.normalized_apply,← B.point_mass (B.rep q),
    image_preimage_eq_inter_range,smul_apply,smul_eq_mul,Measure.restrict_apply hv,B.fiber_eq]

lemma place_ae {p : G → Prop} (h : ∀ᵐ x ∂η, p x) (q : G ⧸ B.H) :
    ∀ᵐ z ∂B.normalized η, p (B.place q z) :=
  (B.at_mp η q).quasiMeasurePreserving.ae
    (Measure.ae_smul_measure (ae_restrict_of_ae h) _)

variable [T2Space G] {π : Equiv.Perm (G ⧸ B.H)}

lemma restrict_map (mp : MeasurePreserving T η η)
    (dest : ∀ᵐ x ∂η, B.index (T x) = π (B.index x)) (q : G ⧸ B.H) :
    ∃ f : B.H → B.H, MeasurePreserving f (B.normalized η) (B.normalized η) ∧
      ∀ᵐ z ∂B.normalized η, T (B.place q z) = B.place (π q) (f z) := by
  let r := π q
  have hq : ∀ᵐ z ∂B.normalized η, B.index (T (B.place q z)) = r := by
    filter_upwards [B.place_ae dest q] with z hz
    exact hz.trans (congrArg π (B.index_at q z))
  have e := B.fiber_eq_ae mp q r hq
  have mr : MeasurableSet (B.fiber r) := by
    rw [B.fiber_eq]
    exact (B.compact_range _).measurableSet
  have pt := mp.restrict_preimage mr
  rw [← Measure.restrict_congr_set e] at pt
  have prod := (pt.smul_measure (η B.H)⁻¹).comp (B.at_mp η q)
  let g := Function.extend (B.place r) id (fun _ => (1:B.H))
  have mg : Measurable g :=
    (B.embedding _).measurable_extend measurable_id measurable_const
  let f := g ∘ (T ∘ B.place q)
  have mf := mg.comp prod.measurable
  have agree : ∀ᵐ z ∂B.normalized η, T (B.place q z) = B.place r (f z) := by
    filter_upwards [hq] with z hz
    obtain ⟨w,hw⟩ := B.in_range ((B.index_rep r).trans hz.symm)
    change T (B.place q z) = B.place r (g (T (B.place q z)))
    unfold g
    change B.place r w = T (B.place q z) at hw
    rw [← hw,(B.at_inj (B.rep r)).extend_apply]
    rfl
  refine ⟨f,⟨mf,?_⟩,agree⟩
  apply (B.embedding (B.rep r)).map_injective
  rw [Measure.map_map (B.embedding _).measurable mf]
  have agree' : B.place r ∘ f =ᵐ[B.normalized η] T ∘ B.place q :=
    agree.mono (fun _ e => Eq.symm e)
  exact (Measure.map_congr agree').trans (prod.map_eq.trans (B.at_mp η r).map_eq.symm)

end Block
end PoissonGroups
