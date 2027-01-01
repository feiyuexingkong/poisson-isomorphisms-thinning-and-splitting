module

public import AffineMotion

@[expose] public section

/-!
# Simultaneous affine and translation equivariance with sharp errors

Only preservation of the subgroups in the tower is required of the
linear group, in addition to compactness. The base volume conditions
are exactly the two inequalities in the marked theorem.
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
open Marked
variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E] [ProperSpace E]
    [ProperSpace F] [FiniteDimensional F E]
    (U : Tower (V E)) (η : Measure (V E)) [η.IsHaarMeasure] {a b : ℝ}

theorem sharp (mc : IsCompact (M : Set (Operators F E)))
    (s : ∀ k, StableBlock M (U.chain k)) (hb : 0 < b) (hle : b ≤ a)
    (hv : 9*a/b^2 ≤ η.real U.base.H)
    (large : (arity F E : ℝ) * ((arity F E : ℝ) + 2) ≤ b * η.real U.base.H)
    (grow : Tendsto (fun k => η.real (U.chain k).H) atTop atTop) :
    ∃ P Q A B, U.Sharp η a b P Q A B ∧ ∀ g ∈ M, ∀ t,
      Commutes (aff g t) A ∧ Commutes (aff g t) B := by
  have : CompactSpace M := isCompact_iff_compactSpace.mp mc
  have : CompactSpace U.base.H := isCompact_iff_compactSpace.mp U.base.cp
  have := U.base.countableTopology
  have := U.base.probability η
  have := U.base.standard
  have := U.base.diffuse η (nondiscrete F)
  have h : StableBlock M U.base := s 0
  let K := (action h).Part
  have hm : 2 ≤ arity F E := by unfold arity; omega
  have code (n) (hn : arity F E < n) :
      Nonempty (OrderCode (U.base.normalized η) (actions K U.base.H) n) :=
    ⟨Subtuples.extend (by omega) hn (Frame.measurable_code K) (Frame.invariant_code K)
      (Frame.diffuse_code K _ (frame η h))⟩
  obtain ⟨hs,le⟩ := scale_from_volume hb hle hv
  have ok : Adequate (a * η.real U.base.H) (b * η.real U.base.H) (arity F E) :=
    ⟨hs,le,large,hm⟩
  have tr (t : V E) : Preserves U.nest (frames h) (actions K U.base.H)
      (U.translation t).perm (U.translation t).coord :=
    preserves_frames (g := 1) (t := t) h M.one_mem (U.translation t)
  obtain ⟨P,Q,A,B,q,act⟩ := U.construct η (nondiscrete F) (hb.trans_le hle) hb grow _
    (ready_frames h η) (action h).includes (action_preserving η h) code hm ok.plan tr
  refine ⟨P,Q,A,B,q,?_⟩
  intro g hg t
  exact act _ (motion s hg t) (preserves_frames h hg _)

end Affine
end PoissonGroups
