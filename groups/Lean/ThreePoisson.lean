module

public import ThreeLayer

@[expose] public section

/-!
# Regrouping the three-color row laws

Summing over the input count and applying the corresponding projection
identifies the unconditional Poisson marginal of each color.
-/

open MeasureTheory Set Function Filter IIDCloud Real FinitePoissonSplitting
open UniversalPoisson.Codes
open scoped ENNReal
noncomputable section
namespace PoissonGroups
namespace Three

variable {S Y : Type*} [MeasurableSpace S] [MeasurableSpace Y]
    {ν : Measure S} {ρ : Measure Y} {G : Set (S ≃ᵐ S)}
    {a b c d r : ℝ} {m n : ℕ} {T : Plan a b c m}

lemma mapping [MeasurableEq S] [MeasurableEq Y] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ρ] {p : Cell → ℕ} {F : Cloud S → Cloud Y}
    (ha : 0 < a+(b+c)) (hr : 0 < r) (sum : a+(b+c) = r+d)
    (projection : Projection T.W p r d) (mf : Measurable F)
    (layers : ∀ n, RowLaw T ν ρ p (F ∘ sample (n := n))) :
    (process ν (a+(b+c))).map F = process ρ r := by
  have := process_probability ν ha.le
  have := process_probability ρ hr.le
  ext U hu
  rw [Measure.map_apply mf hu]
  suffices eq : (process ν (a+(b+c))).real (F ⁻¹' U) = (process ρ r).real U by
    simpa only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] using
      congrArg ENNReal.ofReal eq
  let f i := (iid ρ i).real (sample ⁻¹' U)
  have bd (i) : ‖f i‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (show 0 ≤ f i from measureReal_nonneg)]
    exact measureReal_le_one
  have g := T.regroup (f := fun x => f (p x)) (projection f bd)
  have q := g.mul_left (exp (-(a+(b+c))))
  have input := process_sum_real ν ha.le (mf hu)
  have s : HasSum (fun n => exp (-(a+(b+c))) *
      ∑ j : T.Menu n, T.W j.val * f (p j.val)) ((process ν (a+(b+c))).real (F ⁻¹' U)) := by
    refine input.congr_fun ?_
    intro i
    rw [mul_assoc]
    exact congrArg (fun z => exp (-(a+(b+c))) * z) (layers i U hu).symm
  refine (s.unique q).trans ?_
  rw [← mul_assoc,← Real.exp_add,show -(a+(b+c))+d = -r by rw [sum]; ring,
    ← tsum_mul_left,← (process_sum_real ρ hr.le hu).tsum_eq]
  exact tsum_congr fun i => (mul_assoc _ _ _).symm

end Three
end PoissonGroups
