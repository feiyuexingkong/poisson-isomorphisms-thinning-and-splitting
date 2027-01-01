module

public import AffinePosition

@[expose] public section

/-!
# Continuous linear changes of coordinates

The additive space is viewed as a multiplicative group for use with
the coset construction. Operators are units of the algebra of continuous
endomorphisms. In finite dimension these are precisely the invertible
linear maps, with their usual topology.
-/

open MeasureTheory Set Function Filter TopologicalSpace IIDCloud Multiplicative
open scoped Pointwise Topology ENNReal

noncomputable section
namespace PoissonGroups
namespace Affine

variable {F E : Type*} [NontriviallyNormedField F] [NormedAddCommGroup E]
  [NormedSpace F E]

def lin (g : Operators F E) (x : V E) : V E := ofAdd (g.val (toAdd x))

def aff (g : Operators F E) (t x : V E) : V E := t * lin g x

@[simp] lemma lin_one (x : V E) : lin (1 : Operators F E) x = x := rfl

lemma lin_comp (g h : Operators F E) (x : V E) :
    lin (g*h) x = lin g (lin h x) := rfl

@[simp] lemma lin_inv (g : Operators F E) (x : V E) :
    lin g⁻¹ (lin g x) = x := by rw [← lin_comp,inv_mul_cancel,lin_one]

@[simp] lemma lin_inv' (g : Operators F E) (x : V E) :
    lin g (lin g⁻¹ x) = x := by rw [← lin_comp,mul_inv_cancel,lin_one]

@[simp] lemma lin_zero (g : Operators F E) : lin g 1 = 1 :=
  congrArg ofAdd (map_zero g.val)

lemma lin_mul (g : Operators F E) (x y : V E) :
    lin g (x*y) = lin g x * lin g y :=
  congrArg ofAdd (map_add g.val (toAdd x) (toAdd y))

lemma lin_cont : Continuous (fun p : Operators F E × V E => lin p.1 p.2) :=
  continuous_ofAdd.comp ((Units.continuous_val.comp continuous_fst).clm_apply
    (continuous_toAdd.comp continuous_snd))

def coordinate (g : Operators F E) : V E ≃ₜ* V E where
  toFun := lin g
  invFun := lin g⁻¹
  left_inv := lin_inv g
  right_inv := lin_inv' g
  map_mul' := lin_mul g
  continuous_toFun := lin_cont.comp (continuous_const.prodMk continuous_id)
  continuous_invFun := lin_cont.comp (continuous_const.prodMk continuous_id)

def mapE (g : Operators F E) (t : V E) : E →ᵃ[F] E :=
  AffineMap.const F E (toAdd t) + g.val.toLinearMap.toAffineMap

lemma mapE_apply (g : Operators F E) (t x : V E) :
    mapE g t (toAdd x) = toAdd (aff g t x) := rfl

lemma lin_ext {g h : Operators F E} (e : ∀ x, lin g x = lin h x) : g = h :=
  Units.ext (ContinuousLinearMap.ext fun x => congrArg toAdd (e (ofAdd x)))

lemma mapE_inj {g h : Operators F E} {s t : V E} (e : mapE g s = mapE h t) : g = h := by
  have eq (x : V E) : s * lin g x = t * lin h x :=
    toAdd.injective (congrArg (fun a : E →ᵃ[F] E => a (toAdd x)) e)
  have p := eq 1
  rw [lin_zero,lin_zero,mul_one,mul_one] at p
  subst t
  exact lin_ext (fun x => mul_left_cancel (eq x))

def StableBlock (M : Subgroup (Operators F E)) (B : Block (V E)) :=
  ∀ g ∈ M, ∀ x ∈ B.H, lin g x ∈ B.H

lemma stable_iff {M : Subgroup (Operators F E)} {B : Block (V E)}
    (h : StableBlock M B) {g : Operators F E} (hg : g ∈ M) (x : V E) :
    lin g x ∈ B.H ↔ x ∈ B.H :=
  ⟨fun p => (lin_inv g x) ▸ h _ (M.inv_mem hg) _ p, h _ hg _⟩

variable [MeasurableSpace E] [BorelSpace E] [ProperSpace E] (η : Measure (V E)) [η.IsHaarMeasure]
  {M : Subgroup (Operators F E)} {B : Block (V E)}

lemma stable_mp (h : StableBlock M B) {g : Operators F E} (hg : g ∈ M) :
    MeasurePreserving (lin g) η η := by
  let R : PositiveCompacts (V E) := ⟨⟨B.H,B.cp⟩,by
    change (interior (B.H : Set (V E))).Nonempty
    rw [B.op.interior_eq]
    exact ⟨1,B.H.one_mem⟩⟩
  have mp : Measurable (coordinate g) := (coordinate g).continuous.measurable
  refine ⟨mp,?_⟩
  have := ContinuousMulEquiv.isHaarMeasure_map η (coordinate g)
  have eq : coordinate g ⁻¹' (R : Set (V E)) = R := Set.ext (stable_iff h hg)
  have z : η.map (coordinate g) R = η R := by
    rw [Measure.map_apply mp (show MeasurableSet (R : Set _) from B.op.measurableSet),eq]
  exact (Measure.haarMeasure_unique (η.map (coordinate g)) R).trans
    ((congrArg (· • Measure.haarMeasure R) z).trans (Measure.haarMeasure_unique η R).symm)

lemma affine_mp (h : StableBlock M B) {g : Operators F E} (hg : g ∈ M) (t : V E) :
    MeasurePreserving (aff g t) η η :=
  (measurePreserving_mul_left η t).comp (stable_mp η h hg)

end Affine
end PoissonGroups
