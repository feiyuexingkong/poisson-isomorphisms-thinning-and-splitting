module

public import CodingLower

@[expose] public section

/-!
# Nonasymptotic upper bounds for the same marked split

Apply the measurable restriction from the parent to the target base
coset. Prediction of a function of the target cannot cost more than
prediction of the entire target.
-/

open MeasureTheory MeasurableSpace Set Filter Function TopologicalSpace IIDCloud
open UniversalPoisson.Codes FinitePoissonSplitting
open scoped ENNReal Pointwise

noncomputable section
namespace PoissonGroups

open Marked
namespace Tower

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
    [WeaklyLocallyCompactSpace G] (U : Tower G) (x : G) (k : ℕ)
    {A B : Config G → Config (G × ℝ)}
    {η : Measure G} {a b : ℝ} {μ : Measure (Config G)}

lemma single_narrow [IsProbabilityMeasure μ] :
    U.singleRisk x k μ A ≤ risk μ (Config.cut (U.sizeBox x k)) (look (U.sizeBox x k) A) := by
  have := group_standard G
  have : Nonempty (Cloud (G × ℝ)) := ⟨∅⟩
  have e : sectionOf (U.sizeBox x 0) ∘ look (U.sizeBox x k) A = look (U.sizeBox x 0) A :=
    funext (narrow (U.sizeBox x k) (U.sizeBox x 0) (U.base_sub x k))
  unfold singleRisk
  rw [← e]
  exact risk_function _ (section_meas (U.compact_box x 0).measurableSet _)

lemma joint_narrow [IsProbabilityMeasure μ] :
    U.jointRisk x k μ A B ≤ risk μ (Config.cut (U.sizeBox x k))
      (fun X => (look (U.sizeBox x k) A X,look (U.sizeBox x k) B X)) := by
  have := group_standard G
  have : Nonempty (Cloud (G × ℝ)) := ⟨∅⟩
  let f := sectionOf (U.sizeBox x 0)
  have mf := section_meas (U.compact_box x 0).measurableSet (U.sizeBox x 0)
  let T (j : ℕ) := fun X => (look (U.sizeBox x j) A X,look (U.sizeBox x j) B X)
  have e : Prod.map f f ∘ T k = T 0 := by
    funext X
    exact Prod.ext (narrow (U.sizeBox x k) (U.sizeBox x 0) (U.base_sub x k) X) (narrow (U.sizeBox x k) (U.sizeBox x 0) (U.base_sub x k) X)
  change risk μ _ (T 0) ≤ risk μ _ (T k)
  rw [← e]
  exact risk_function _ (mf.prodMap mf)

theorem upper (p : U.Exact η μ a b A B x k) [IsProbabilityMeasure μ] :
    U.singleRisk x k μ A ≤ Real.exp (-b * η.real (U.box x k)) ∧
    U.singleRisk x k μ B ≤ Real.exp (-a * η.real (U.box x k)) ∧
    U.jointRisk x k μ A B ≤ 2 * Real.exp (-min a b * η.real (U.box x k)) := by
  obtain ⟨r,s,t⟩ := p
  refine ⟨(U.single_narrow x k).trans (r.trans_le (sub_le_self _ (Real.exp_pos _).le)),
    (U.single_narrow x k).trans (s.trans_le (sub_le_self _ (Real.exp_pos _).le)),
    (U.joint_narrow x k).trans (t.trans_le ?_)⟩
  apply (sub_le_self _ (mul_nonneg zero_le_two (Real.exp_pos _).le)).trans
  rw [two_mul]
  exact add_le_add (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (neg_le_neg (min_le_right _ _)) measureReal_nonneg))
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) measureReal_nonneg))

end Tower
end PoissonGroups
