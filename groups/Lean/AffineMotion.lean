module

public import AffineFrames

@[expose] public section

/-!
# Common coordinates for affine transport

Every comparison of two points is made in the frame block, including
comparisons between candidates from two different base cosets. Its
change of representative is a single element of the block action.
-/

open MeasureTheory MeasurableSpace Set Filter Function TopologicalSpace IIDCloud
open UniversalPoisson.Codes FinitePoissonSplitting
open scoped ENNReal Pointwise

open Multiplicative EquivariantThinning.Cube
noncomputable section
namespace PoissonGroups
namespace Affine
open Binary

variable {F E : Type*} [NontriviallyNormedField F] [NormedAddCommGroup E] [NormedSpace F E]
    {M : Subgroup (Operators F E)} {B : Block (V E)}
variable [MeasurableSpace E] [BorelSpace E] {U : Tower (V E)}
    {g : Operators F E} {t : V E}

def motion (s : ∀ k, StableBlock M (U.chain k)) (hg : g ∈ M) (t : V E) :
    U.Motion (aff g t) where
  bij := aff_bij g t
  stable i := index_iff (s i) hg t
  lin :=
    { toFun := fun x => ⟨lin g x.val,s 0 _ hg _ x.property⟩
      invFun := fun x => ⟨lin g⁻¹ x.val,s 0 _ (M.inv_mem hg) _ x.property⟩
      left_inv := fun _ => Subtype.ext (lin_inv _ _)
      right_inv := fun _ => Subtype.ext (lin_inv' _ _)
      measurable_toFun := ((coordinate g).continuous.measurable.comp measurable_subtypeVal).subtype_mk
      measurable_invFun := ((coordinate g⁻¹).continuous.measurable.comp measurable_subtypeVal).subtype_mk }
  mul x z := aff_mul g t x z.val

variable (h : StableBlock M U.base) (hg : g ∈ M) (r : U.Motion (aff g t))

def chartPart (h : StableBlock M U.base) (hg : g ∈ M)
    (r : U.Motion (aff g t)) (i : U.Site) : (action h).Part :=
  ⟨r.offset i,⟨g,hg⟩⟩

omit [BorelSpace E] in
lemma chart_change (i : U.Site) (x : V E) :
    (U.base.rep (r.perm i))⁻¹ * aff g t x =
      chartPart h hg r i • ((U.base.rep i)⁻¹ * x) := by
  have e := aff_mul g t (U.base.rep i) ((U.base.rep i)⁻¹ * x)
  rw [mul_inv_cancel_left,← r.origin i] at e
  rw [e,Block.place,Block.atPoint,mul_assoc,inv_mul_cancel_left]
  rfl

lemma coord_chart (i : U.Site) (z : U.base.H) :
    r.coord i z = chartPart h hg r i • z := by
  have e := chart_change h hg r i (U.base.place i z)
  rw [← r.at_point,Block.place,Block.place,Block.atPoint,Block.atPoint,
    inv_mul_cancel_left,inv_mul_cancel_left] at e
  exact Subtype.ext e

variable [ProperSpace E]

include hg in
theorem preserves_frames :
    Preserves U.nest (frames h) (actions (action h).Part U.base.H) r.perm r.coord := by
  refine ⟨r.cells,?_,?_,?_⟩
  · intro i
    exact ⟨chartPart h hg r i,MeasurableEquiv.ext (funext fun x => (coord_chart h hg r i x).symm)⟩
  · intro i P
    rcases P with _ | P
    · rfl
    change Frame.code (action h).Part (fun j => r.coord i (P j)) = Frame.code (action h).Part P
    simp only [coord_chart h hg r]
    exact Frame.invariant_code (action h).Part _ ⟨chartPart h hg r i,rfl⟩ _
  intro i P j x
  rcases P with _ | P
  · rfl
  change position h (fun k => r.coord i (P k))
    ((U.base.rep (r.perm i))⁻¹ * U.base.place (r.perm j) (r.coord j x)) =
      position h P ((U.base.rep i)⁻¹ * U.base.place j x)
  rw [r.at_point,chart_change h hg r]
  simp only [coord_chart h hg r]
  exact position_move h _ _ _

end Affine
end PoissonGroups
