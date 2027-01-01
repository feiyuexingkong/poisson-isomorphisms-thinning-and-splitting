module

public import Euclidean
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.Normed.Affine.MazurUlam
public import Mathlib.Geometry.Euclidean.PerpBisector

@[expose] public section

/-!
# Measurable orthonormalization with covariance under reflections

The Gram--Schmidt recursion is defined on every tuple. On independent
tuples the orthonormal basis used below is exactly its normalization.
-/
open MeasureTheory Set Function InnerProductSpace
open scoped RealInnerProductSpace
noncomputable section
namespace UniversalPoisson.Frames

variable {d : ℕ}

abbrev Vectors (d : ℕ) := Fin d → Space d

theorem gram_eq (v : Vectors d) (i : Fin d) :
    gramSchmidt ℝ v i = v i - ∑ j ∈ Finset.Iio i,
      (⟪gramSchmidt ℝ v j,v i⟫ / ‖gramSchmidt ℝ v j‖^2) • gramSchmidt ℝ v j := by
  simpa using (eq_sub_iff_add_eq.mpr (gramSchmidt_def'' ℝ v i).symm)

theorem gram_meas (i : Fin d) : Measurable (fun v : Vectors d => gramSchmidt ℝ v i) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    simp only [gram_eq (i := i)]
    apply (measurable_pi_apply i).sub
    apply Finset.measurable_sum
    intro j hj
    have m := ih j (Finset.mem_Iio.mp hj)
    have mi : Measurable (fun v : Vectors d => ⟪gramSchmidt ℝ v j,v i⟫) :=
      continuous_inner.measurable.comp (m.prodMk (measurable_pi_apply i))
    exact (mi.div (m.norm.pow_const 2)).smul m

theorem gram_cov (L : Space d ≃ₗᵢ[ℝ] Space d) (v : Vectors d) (i : Fin d) :
    gramSchmidt ℝ (L ∘ v) i = L (gramSchmidt ℝ v i) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rw [gram_eq,gram_eq v,map_sub,map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [ih j (Finset.mem_Iio.mp hj),comp_apply,L.inner_map_map,L.norm_map,map_smul]

theorem normed_meas (i : Fin d) :
    Measurable (fun v : Vectors d => gramSchmidtNormed ℝ v i) := by
  have m := gram_meas i
  simp only [gramSchmidtNormed, RCLike.ofReal_real_eq_id, id_eq]
  exact m.norm.inv.smul m

theorem normed_cov (L : Space d ≃ₗᵢ[ℝ] Space d) (v : Vectors d) (i : Fin d) :
    gramSchmidtNormed ℝ (L ∘ v) i = L (gramSchmidtNormed ℝ v i) := by
  rw [gramSchmidtNormed,gramSchmidtNormed,gram_cov,L.norm_map,map_smul]

abbrev Frame (d : ℕ) := {v : Vectors d // LinearIndependent ℝ v}

def basis (v : Frame d) : OrthonormalBasis (Fin d) ℝ (Space d) :=
  gramSchmidtOrthonormalBasis (by simp [Space]) v.val

theorem basis_eq (v : Frame d) (i : Fin d) : basis v i = gramSchmidtNormed ℝ v.val i := by
  apply gramSchmidtOrthonormalBasis_apply
  exact (gramSchmidtNormed_linearIndependent v.property).ne_zero i

theorem basis_meas (i : Fin d) : Measurable (fun v : Frame d => basis v i) := by
  simp only [basis_eq]
  exact (normed_meas i).comp measurable_subtypeVal

theorem basis_cov {v w : Frame d} (L : Space d ≃ₗᵢ[ℝ] Space d)
    (e : w.val = L ∘ v.val) (i : Fin d) : basis w i = L (basis v i) := by
  rw [basis_eq,basis_eq,e,normed_cov]

end UniversalPoisson.Frames
