module

public import LargeBlocks
public import EndpointGap
public import Mathlib.MeasureTheory.Measure.Comap

@[expose] public section

/-!
# Compact open cosets

The probability measure used on a block is the normalized pullback of
the given Haar measure. Each compact set meets only finitely many left
cosets. No choice of point coordinates is needed to define the rule.
-/

open MeasureTheory Set Filter Function Topology
open scoped ENNReal Pointwise

noncomputable section
namespace PoissonGroups

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

structure Block (G : Type*) [Group G] [TopologicalSpace G] where
  H : Subgroup G
  op : IsOpen (H : Set G)
  cp : IsCompact (H : Set G)

namespace Block

variable (B : Block G)

def atPoint (g : G) (h : B.H) := g * (h:G)

omit [IsTopologicalGroup G] in
lemma at_inj (g : G) : Injective (B.atPoint g) :=
  fun _ _ e => Subtype.ext (mul_left_cancel e)

lemma at_continuous (g : G) : Continuous (B.atPoint g) :=
  continuous_const.mul continuous_subtypeVal

lemma compact_range (g : G) : IsCompact (range (B.atPoint g)) := by
  have : CompactSpace B.H := isCompact_iff_compactSpace.mp B.cp
  exact isCompact_range (B.at_continuous g)

omit [IsTopologicalGroup G] in
lemma at_class (g : G) (h : B.H) :
    (QuotientGroup.mk (B.atPoint g h) : G ⧸ B.H) = QuotientGroup.mk g := by
  symm
  exact QuotientGroup.eq.mpr (by simp [atPoint])

omit [IsTopologicalGroup G] in
lemma in_range {g x : G} (h :
    (QuotientGroup.mk g : G ⧸ B.H) = QuotientGroup.mk x) :
    x ∈ range (B.atPoint g) :=
  ⟨⟨g⁻¹*x,QuotientGroup.eq.mp h⟩,mul_inv_cancel_left g x⟩

/-- A finite list of pairwise different cosets covers each compact set. -/
theorem cover {K : Set G} (hk : IsCompact K) :
    ∃ n : ℕ, ∃ r : Fin n → G, Injective (fun i => (QuotientGroup.mk (r i) : G ⧸ B.H)) ∧
      ∀ x ∈ K, ∃ i h, B.atPoint (r i) h = x := by
  let q : G → G ⧸ B.H := QuotientGroup.mk
  let : DiscreteTopology (G ⧸ B.H) := QuotientGroup.discreteTopology B.op
  have fin : (q '' K).Finite := (hk.image QuotientGroup.continuous_mk).finite_of_discrete
  let := fin.fintype
  let e := (Fintype.equivFin (q '' K)).symm
  choose p hp using (show ∀ a : G ⧸ B.H, ∃ g, q g = a from
    fun a => QuotientGroup.mk_surjective a)
  refine ⟨_,fun i => p (e i).val,?_,?_⟩
  · intro i j eq
    change q (p _) = q (p _) at eq
    rw [hp,hp] at eq
    exact e.injective (Subtype.ext eq)
  · intro x hx
    let a : q '' K := ⟨q x,x,hx,rfl⟩
    refine ⟨e.symm a,B.in_range ?_⟩
    change q (p _) = q x
    rw [hp,e.apply_symm_apply]

variable [MeasurableSpace G] [BorelSpace G]

lemma embedding (g : G) : MeasurableEmbedding (B.atPoint g) :=
  (MeasurableEquiv.mulLeft g).measurableEmbedding.comp (MeasurableEmbedding.subtypeVal
    B.op.measurableSet)

def normalized (η : Measure G) : Measure B.H :=
  (η B.H)⁻¹ • η.comap (Subtype.val : B.H → G)

omit [IsTopologicalGroup G] in
lemma normalized_apply (η : Measure G) (U : Set B.H) :
    B.normalized η U = (η B.H)⁻¹ * η (Subtype.val '' U) := by
  rw [normalized,smul_apply,smul_eq_mul]
  exact congrArg (_ * ·) ((MeasurableEmbedding.subtypeVal B.op.measurableSet).comap_apply η U)

variable (η : Measure G) [η.IsHaarMeasure]

omit [IsTopologicalGroup G] [BorelSpace G] in
lemma pos : 0 < η B.H := B.op.measure_pos η ⟨1,B.H.one_mem⟩
omit [IsTopologicalGroup G] [BorelSpace G] in
lemma finite_volume : η B.H ≠ ∞ := B.cp.measure_lt_top.ne
omit [IsTopologicalGroup G] [BorelSpace G] in
lemma volume_pos : 0 < η.real B.H := ENNReal.toReal_pos (B.pos η).ne' (B.finite_volume η)

omit [IsTopologicalGroup G] in
lemma probability : IsProbabilityMeasure (B.normalized η) where
  measure_univ := by
    rw [B.normalized_apply,image_univ,Subtype.range_coe]
    exact ENNReal.inv_mul_cancel (B.pos η).ne' (B.finite_volume η)

lemma left_invariant : (B.normalized η).IsMulLeftInvariant where
  map_mul_left_eq_self g := by
    apply Measure.ext
    intro U hu
    rw [Measure.map_apply (measurable_const_mul g) hu,B.normalized_apply,B.normalized_apply]
    have eq : (Subtype.val : B.H → G) '' ((fun y => g*y) ⁻¹' U) =
        (fun y => (g:G) * y) ⁻¹' (Subtype.val '' U) := by
      ext y
      constructor
      · rintro ⟨z,hz,rfl⟩
        exact ⟨g*z,hz,rfl⟩
      · rintro ⟨z,hz,he⟩
        refine ⟨g⁻¹ * z,?_,?_⟩
        · change g * (g⁻¹*z) ∈ U
          rwa [mul_inv_cancel_left]
        · change (g:G)⁻¹ * (z:G) = y
          rw [he,inv_mul_cancel_left]
    rw [eq,measure_preimage_mul]

lemma diffuse [T2Space G] [WeaklyLocallyCompactSpace G] (hnd : ¬ DiscreteTopology G) :
    NullSingletonClass (B.normalized η) := by
  have : (𝓝[≠] (1:G)).NeBot := ⟨fun h => hnd
    (discreteTopology_iff_isOpen_singleton_one.mpr
      ((isOpen_singleton_iff_punctured_nhds 1).mpr h))⟩
  constructor
  intro x
  rw [B.normalized_apply,image_singleton,measure_singleton,mul_zero]

lemma translate_volume (g : G) (U : Set B.H) :
    η.real (B.atPoint g '' U) = η.real B.H * (B.normalized η).real U := by
  have eq : B.atPoint g '' U = g • (Subtype.val '' U : Set G) :=
    by
      change B.atPoint g '' U = (g * ·) '' (Subtype.val '' U)
      rw [image_image]
      rfl
  rw [eq,measureReal_def,measure_smul,measureReal_def,measureReal_def,
    B.normalized_apply,ENNReal.toReal_mul,ENNReal.toReal_inv,← mul_assoc,
    mul_inv_cancel₀ (show (η B.H).toReal ≠ 0 from (B.volume_pos η).ne'),one_mul]

end Block

lemma scale_from_volume {a b v : ℝ} (hb : 0 < b) (hle : b ≤ a)
    (h : 9*a/b^2 ≤ v) : Scale (a*v) (b*v) ∧ b*v ≤ a*v := by
  have hp := hb.trans_le hle
  have hv := (show 0 < 9*a/b^2 by positivity).trans_le h
  have hg := (div_le_iff₀ (by positivity : 0 < b^2)).mp h
  have ge : 9 ≤ b*v := by
    apply (mul_le_mul_iff_right₀ hb).mp
    nlinarith
  have le := mul_le_mul_of_nonneg_right hle hv.le
  exact ⟨⟨ge.trans le,ge,by nlinarith [mul_le_mul_of_nonneg_right hg hv.le]⟩,le⟩

end PoissonGroups
