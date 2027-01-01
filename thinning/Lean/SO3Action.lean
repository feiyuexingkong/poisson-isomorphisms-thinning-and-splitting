module

public import LabelSphere
public import CompactAction

@[expose] public section

/-!
# The topology and joint action of SO(3)

The group is the subgroup of determinant-one linear isometries of
Euclidean three-space, equipped with the operator norm topology.
-/
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace EquivariantThinning
namespace Label

def SO3 : Subgroup (Vec ≃ₗᵢ[ℝ] Vec) where
  carrier := {g | LinearMap.det g.toLinearMap = 1}
  one_mem' := LinearMap.det_id
  mul_mem' := by
    intro g h a b
    change LinearMap.det (g.toLinearMap.comp h.toLinearMap) = 1
    rw [LinearMap.det_comp,show LinearMap.det g.toLinearMap = 1 from a,
      show LinearMap.det h.toLinearMap = 1 from b,mul_one]
  inv_mem' := by
    intro g a
    change LinearMap.det (g.toLinearEquiv.symm : Vec →ₗ[ℝ] Vec) = 1
    rw [LinearEquiv.det_coe_symm,show LinearMap.det (g.toLinearEquiv : Vec →ₗ[ℝ] Vec) = 1
      from a,inv_one]

def op (g : SO3) : Vec →L[ℝ] Vec := g.val.toContinuousLinearEquiv.toContinuousLinearMap

instance : TopologicalSpace SO3 := TopologicalSpace.induced op inferInstance

lemma continuous_op : Continuous op := continuous_induced_dom

lemma inv_bound (g h : SO3) : ‖op g⁻¹ - op h⁻¹‖ ≤ ‖op g - op h‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  have h1 := (op h - op g).le_opNorm (h.val.symm x)
  rw [h.val.symm.norm_map,norm_sub_rev (op h) (op g)] at h1
  change ‖g.val.symm x - h.val.symm x‖ ≤ _
  rw [← g.val.norm_map (g.val.symm x - h.val.symm x),map_sub,
    LinearIsometryEquiv.apply_symm_apply]
  change ‖h.val (h.val.symm x) - g.val (h.val.symm x)‖ ≤ _ at h1
  rwa [LinearIsometryEquiv.apply_symm_apply] at h1

lemma inv_dist (g h : SO3) :
    dist (op g⁻¹) (op h⁻¹) = dist (op g) (op h) := by
  rw [dist_eq_norm,dist_eq_norm]
  exact le_antisymm (inv_bound g h) (by simpa using inv_bound g⁻¹ h⁻¹)

instance : IsTopologicalGroup SO3 where
  continuous_mul := by
    apply continuous_induced_rng.mpr
    exact (continuous_op.comp continuous_fst).clm_comp (continuous_op.comp continuous_snd)
  continuous_inv := by
    apply continuous_induced_rng.mpr
    apply continuous_iff_continuousAt.mpr
    intro g
    rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
    simp only [Function.comp_apply,inv_dist]
    exact tendsto_iff_dist_tendsto_zero.mp (continuous_op.tendsto g)

instance : MulAction SO3 World where
  smul g p := (p.1,Sphere.symmetry g.val p.2)
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

instance : ContinuousSMul SO3 World where
  continuous_smul := by
    have h : Continuous (fun p : SO3 × World => op p.1 (p.2.2 : Vec)) :=
      (continuous_op.comp continuous_fst).clm_apply
        (continuous_subtypeVal.comp (continuous_snd.comp continuous_snd))
    exact (continuous_fst.comp continuous_snd).prodMk
      (h.subtype_mk (fun p => (Sphere.symmetry p.1.val p.2.2).property))

theorem simultaneous_rotations : action = CompactAction.actions SO3 World := by
  ext g
  constructor
  · rintro ⟨_,⟨L,h,rfl⟩,rfl⟩
    exact ⟨⟨L,h⟩,fun _ => rfl⟩
  · rintro ⟨h,e⟩
    exact ⟨_,⟨h.val,h.property,rfl⟩,MeasurableEquiv.ext (funext e)⟩

end Label
end EquivariantThinning
