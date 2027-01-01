module

public import ForestCounts

@[expose] public section

/-!
# Independent local codes on disjoint windows

Here a record may reveal the entire count of its cell. This is the
law needed for the preliminary product isomorphism.
-/
open MeasureTheory Set Function Filter ProbabilityTheory Bornology
open scoped NNReal ENNReal
noncomputable section
namespace UniversalPoisson.Tree
open Codes Config

variable {I E : Type*} [MetricSpace E] [MeasurableSpace E]
    {η : Measure E} {r : ℝ≥0} {μ : Measure (Config E)} {A : I → Set E}
    {F : I → Config E × ℝ → ℝ}

structure DisjointCodes (μ : Measure (Config E)) (A : I → Set E)
    (F : I → Config E × ℝ → ℝ) : Prop where
  cell : ∀ i, MeasurableSet (A i)
  apart : Pairwise (Disjoint on A)
  meas : ∀ i, Measurable (F i)
  inside : ∀ i, Inside (A i) (F i)
  fresh : ∀ i, (μ.prod unitLaw).map (F i) = unitLaw

namespace DisjointCodes
variable (a : DisjointCodes μ A F) (P : Poisson η r μ)

include a
theorem measurable : Measurable (Forest.allRecords F) :=
  Measurable.of_eval fun i =>
    (a.meas i).comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))

include P
theorem test (s : Finset I) (B : I → Set ℝ) (mb : ∀ i ∈ s, MeasurableSet (B i)) :
    (∫⁻ x, ∏ i ∈ s, response (F i) (B i) x ∂μ) = ∏ i ∈ s, unitLaw (B i) := by
  classical
  have := P.prob
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have mi := mb i (Finset.mem_insert_self i s)
    have ms (j) (hj : j ∈ s) := mb j (Finset.mem_insert_of_mem hj)
    let H := fun x => ∏ j ∈ s, response (F j) (B j) x
    have mh : Measurable H := Finset.measurable_prod _ fun j hj =>
      response_meas (a.meas j) (ms j hj)
    have e (j : I) (x y : Config E) (he : cut (A j) x = cut (A j) y) :
        response (F j) (B j) x = response (F j) (B j) y :=
      congrArg (fun f : ℝ → ℝ => unitLaw (f ⁻¹' B j)) (funext (a.inside j x y he))
    have outside (x y : Config E) : H (splice (A i) (x,y)) = H y := by
      apply Finset.prod_congr rfl
      intro j hj
      exact e j _ _ (subcut_eq (splice_outside (A i) x y)
        (outside_of_disjoint (a.apart (show i ≠ j by rintro rfl; contradiction))))
    have local_eq (x y : Config E) :
        response (F i) (B i) (splice (A i) (x,y)) = response (F i) (B i) x :=
      e i _ _ (splice_inside (A i) x y)
    have marginal : (∫⁻ x, response (F i) (B i) x ∂μ) = unitLaw (B i) := by
      rw [← a.fresh i,Measure.map_apply (a.meas i) mi,Measure.prod_apply ((a.meas i) mi)]
      rfl
    simp only [Finset.prod_insert hi]
    change (∫⁻ x, response (F i) (B i) x * H x ∂μ) = _
    have mh' : Measurable (fun x => response (F i) (B i) x * H x) :=
      (response_meas (a.meas i) mi).mul mh
    rw [splice_average P (a.cell i) mh']
    simp only [local_eq,outside]
    have inn (y : Config E) :
        (∫⁻ x, response (F i) (B i) x * H y ∂μ) = unitLaw (B i) * H y := by
      rw [lintegral_mul_const _ (response_meas (a.meas i) mi),marginal]
    simp only [inn]
    rw [lintegral_const_mul _ mh,show (∫⁻ y, H y ∂μ) = _ from ih ms]

theorem iid : (μ.prod (Forest.seeds I)).map (Forest.allRecords F) = Forest.seeds I := by
  have := P.prob
  apply Measure.eq_infinitePi
  intro s B mb
  have mp := MeasurableSet.pi s.countable_toSet mb
  rw [Measure.map_apply a.measurable mp,Measure.prod_apply (a.measurable mp),← a.test P s B mb]
  refine lintegral_congr fun x => ?_
  let D := fun i => (fun u => F i (x,u)) ⁻¹' B i
  have md : ∀ i ∈ s, MeasurableSet (D i) := fun i hi =>
    (mb i hi).preimage ((a.meas i).comp measurable_prodMk_left)
  exact Measure.infinitePi_pi _ md

end DisjointCodes
end UniversalPoisson.Tree
