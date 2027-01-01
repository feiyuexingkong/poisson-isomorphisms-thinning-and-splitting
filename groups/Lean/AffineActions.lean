module

public import AffineOperators
public import CompactSemidirect

@[expose] public section

/-!
# Affine symmetries on an invariant compact open subgroup
-/

open MeasureTheory Set Function Filter TopologicalSpace IIDCloud Multiplicative
open scoped Pointwise ENNReal
noncomputable section
namespace PoissonGroups
namespace Affine

variable {F E : Type*} [NontriviallyNormedField F] [NormedAddCommGroup E] [NormedSpace F E]
  {M : Subgroup (Operators F E)} {B : Block (V E)}

def action (h : StableBlock M B) : ActionData B.H M where
  act k x := ⟨lin k.val x.val,h _ k.property _ x.property⟩
  unit _ := rfl
  comp _ _ _ := rfl
  dist k x y := Subtype.ext (lin_mul k.val x.val y.val)
  cont := (lin_cont.comp ((continuous_subtypeVal.comp continuous_fst).prodMk
    (continuous_subtypeVal.comp continuous_snd))).subtype_mk _

lemma apply_action (h : StableBlock M B) (k : (action h).Part) (x : B.H) :
    ((k • x : B.H) : V E) = aff k.op.val k.shift.val x.val := rfl

variable [ProperSpace E] [MeasurableSpace E] [BorelSpace E] (η : Measure (V E)) [η.IsHaarMeasure]

lemma action_preserving (h : StableBlock M B) :
    ∀ g ∈ actions (action h).Part B.H, MeasurePreserving g (B.normalized η) (B.normalized η) := by
  rintro _ ⟨k,rfl⟩
  let f := MeasurableEquiv.smul (α := B.H) k
  let L := aff k.op.val k.shift.val
  have mp : MeasurePreserving L η η := affine_mp η h k.op.property _
  refine ⟨f.measurable,?_⟩
  change (B.normalized η).map f = _
  ext U hu
  have emb := MeasurableEmbedding.subtypeVal B.op.measurableSet
  have e : Subtype.val '' (f ⁻¹' U) = L ⁻¹' (Subtype.val '' U) := by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact ⟨f w,hw,rfl⟩
    · rintro ⟨w,hw,he⟩
      have p : lin k.op.val z ∈ B.H := by
        have hw' : L z ∈ B.H := he ▸ w.property
        change k.shift.val * lin k.op.val z ∈ B.H at hw'
        simpa only [inv_mul_cancel_left] using B.H.mul_mem (B.H.inv_mem k.shift.property) hw'
      let x : B.H := ⟨z,(stable_iff h k.op.property z).mp p⟩
      have eq : f x = w := Subtype.ext he.symm
      exact ⟨x,show f x ∈ U by rwa [eq],rfl⟩
  rw [Measure.map_apply f.measurable hu,B.normalized_apply,B.normalized_apply,e]
  exact congrArg ((η B.H)⁻¹ * ·) (mp.measure_preimage (emb.measurableSet_image' hu).nullMeasurableSet)

variable [ProperSpace F] [FiniteDimensional F E]

def project (B : Block (V E)) (z : B.H) := toAdd z.val

omit [ProperSpace E] in
lemma project_meas : Measurable (project B) :=
  continuous_toAdd.measurable.comp measurable_subtypeVal

lemma project_null (P : AffineSubspace F E) (hne : P ≠ ⊤) :
    ∀ᵐ z ∂B.normalized η, project B z ∉ P := by
  apply (measure_eq_zero_iff_ae_notMem (μ := B.normalized η) (s := project B ⁻¹' (P : Set E))).mp
  rw [B.normalized_apply]
  have z : η (Subtype.val '' (project B ⁻¹' (P : Set E))) = 0 := by
    apply measure_mono_null _ (flat_null η P hne)
    rintro _ ⟨y,hy,rfl⟩
    exact hy
  rw [z,mul_zero]

lemma span_ae (B : Block (V E)) :
    ∀ᵐ x ∂iid (B.normalized η) (Module.finrank F E + 1),
      affineSpan F (range (project B ∘ x)) = ⊤ := by
  have := B.probability η
  filter_upwards [general_position F project_meas (project_null η) _ le_rfl] with x hx
  exact (AffineIndependent.affineSpan_eq_top_iff_card_eq_finrank_add_one hx).mpr
    (Fintype.card_fin _)

lemma frame (h : StableBlock M B) (i : Fin (Module.finrank F E + 2)) :
    ∀ᵐ x ∂iid (B.normalized η) (Module.finrank F E + 2), Frame.Determines (action h).Part x i := by
  have := B.probability η
  have proj := mp_proj (B.normalized η) i.succAboveEmb.injective
  filter_upwards [proj.quasiMeasurePreserving.ae (span_ae (F := F) η B)] with x hx
  intro k hk z
  have e : mapE k.op.val k.shift.val = AffineMap.id F E := by
    apply AffineMap.ext_on hx
    rintro _ ⟨j,rfl⟩
    exact congrArg (project B) (hk _ (i.succAbove_ne j))
  apply Subtype.ext
  apply toAdd.injective
  exact congrArg (fun a : E →ᵃ[F] E => a (project B z)) e

end Affine
end PoissonGroups
