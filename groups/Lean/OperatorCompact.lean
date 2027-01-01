module

public import AffineOperators

@[expose] public section

/-!
# Compactness of bounded linear groups

A uniform operator norm bound also bounds the inverses in the subgroup.
The embedding of the unit group records both maps, so the compactness
argument works directly in the group topology.
-/

open MeasureTheory Set Function Filter TopologicalSpace Metric Multiplicative
open scoped Pointwise Topology
noncomputable section
namespace PoissonGroups
namespace Affine

variable {F E : Type*} [NontriviallyNormedField F] [NormedAddCommGroup E] [NormedSpace F E]

def isometric (F E : Type*) [NontriviallyNormedField F] [NormedAddCommGroup E]
    [NormedSpace F E] : Subgroup (Operators F E) where
  carrier := {g | ∀ x : E, ‖g.val x‖ = ‖x‖}
  one_mem' _ := rfl
  mul_mem' {g h} hg hh x :=
    (hg (h.val x)).trans (hh x)
  inv_mem' {g} hg x := by
    have e : g.val ((g⁻¹).val x) = x := congrArg toAdd (lin_inv' g (ofAdd x))
    exact (hg ((g⁻¹).val x)).symm.trans (congrArg norm e)

lemma isometric_closed : IsClosed (isometric F E : Set (Operators F E)) := by
  have e : (isometric F E : Set (Operators F E)) =
      ⋂ x : E, {g : Operators F E | ‖g.val x‖ = ‖x‖} := by
    ext g
    rw [mem_iInter]
    rfl
  rw [e]
  exact isClosed_iInter fun x =>
    isClosed_eq (Units.continuous_val.clm_apply continuous_const).norm continuous_const

lemma isometric_iff (g : Operators F E) :
    g ∈ isometric F E ↔ Isometry (fun x : E => g.val x) := by
  rw [isometry_iff_dist_eq]
  constructor
  · intro h x y
    simp only [dist_eq_norm,← map_sub]
    exact h _
  · intro h x
    simpa [dist_eq_norm] using h x 0

variable [ProperSpace F] [FiniteDimensional F E]

lemma compact_of_bound (M : Subgroup (Operators F E)) (mc : IsClosed (M : Set (Operators F E)))
    (r : ℝ) (h : ∀ g ∈ M, ‖g.val‖ ≤ r) : IsCompact (M : Set (Operators F E)) := by
  have := FiniteDimensional.proper F (E →L[F] E)
  let U := closedBall (0 : E →L[F] E) r
  have cp : IsCompact U := isCompact_closedBall _ _
  have both := cp.prod (cp.image MulOpposite.continuous_op)
  refine (Units.isClosedEmbedding_embedProduct.isCompact_preimage both).of_isClosed_subset mc ?_
  intro g hg
  rw [mem_preimage,Units.embedProduct_apply]
  exact ⟨mem_closedBall.mpr (by simpa only [dist_zero_right] using h g hg),
    ⟨_,mem_closedBall.mpr (by simpa only [dist_zero_right] using h _ (M.inv_mem hg)),rfl⟩⟩

lemma compact_closure_of_bound (M : Subgroup (Operators F E))
    (r : ℝ) (h : ∀ g ∈ M, ‖g.val‖ ≤ r) :
    IsCompact (M.topologicalClosure : Set (Operators F E)) := by
  apply compact_of_bound M.topologicalClosure M.isClosed_topologicalClosure r
  have cl : IsClosed {g : Operators F E | ‖g.val‖ ≤ r} :=
    isClosed_le Units.continuous_val.norm continuous_const
  exact fun _ hg => closure_minimal (fun _ hx => h _ hx) cl hg

theorem isometric_compact : IsCompact (isometric F E : Set (Operators F E)) := by
  apply compact_of_bound (isometric F E) isometric_closed 1
  intro g hg
  exact g.val.opNorm_le_bound zero_le_one fun x => by rw [one_mul]; exact (hg x).le

end Affine
end PoissonGroups
