module

public import HazardFirst
public import TransformUnique

@[expose] public section

/-!
# A common first-hit law for two bounded-hazard distributions
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace RenewalSymmetry.Hazard

def hit (J : Measure ℝ) (d r : ℝ) :=
  firstLaw (success J d r) (J - success J d r)

/-- The success and failure measures enter the transfer theorem with
source J and common gap law V. -/
def Reaches (J V : Measure ℝ) : Prop :=
  ∃ A B : Measure ℝ, A + B = J ∧ A ≠ 0 ∧ firstLaw A B = V

variable {J P : Measure ℝ} {f g : ℝ → ℝ} {K c d r z : ℝ} [IsProbabilityMeasure J]

theorem Bounds.hit_probability (h : Bounds J f K c d) (hK : 0 < K) (hd : 0 < d)
    (hr : 0 < r) (small : r < c * Real.exp (-(K*d))) :
    IsProbabilityMeasure (hit J d r) :=
  probability_split (h.success_le hK hd hr small) (success_ne h.positive hr d)

theorem Bounds.hit_positive (h : Bounds J f K c d) (hK : 0 < K) (hd : 0 < d)
    (hr : 0 < r) (small : r < c * Real.exp (-(K*d))) :
    ∀ᵐ x ∂hit J d r, 0 < x :=
  positive_split h.positive (h.success_le hK hd hr small)

theorem Bounds.hit_transform (h : Bounds J f K c d) (hK : 0 < K) (hd : 0 < d)
    (hr : 0 < r) (small : r < c * Real.exp (-(K*d))) (hz : 0 < z) :
    ltVal z (hit J d r) = ENNReal.ofReal
      ((r * Real.exp (-z*d)) / (z + r * Real.exp (-z*d))) := by
  have p := real_lt h.positive hz
  have y : 0 < (1 - (ltVal z J).toReal) / z := div_pos (sub_pos.mpr p) hz
  have w : 0 < r * Real.exp (-z*d) := by positivity
  rw [hit,first_transform h.positive (h.success_le hK hd hr small) hz,
    success_transform h.positive hr hz d,ENNReal.toReal_ofReal (mul_pos w y).le,
    common_hit p w hz]

theorem Bounds.reaches (h : Bounds J f K c d)
    (hK : 0 < K) (hd : 0 < d) (hr : 0 < r) (small : r < c * Real.exp (-(K*d))) :
    Reaches J (hit J d r) :=
  ⟨_,_,split (h.success_le hK hd hr small),success_ne h.positive hr d,rfl⟩

variable [IsProbabilityMeasure P]

theorem common_hit_transforms (h : Bounds J f K c d) (q : Bounds P g K c d)
    (hK : 0 < K) (hd : 0 < d) (hr : 0 < r) (small : r < c * Real.exp (-(K*d))) :
    ∀ z : ℝ, 0 < z → ltVal z (hit J d r) = ltVal z (hit P d r) := by
  intro z hz
  rw [h.hit_transform hK hd hr small hz,q.hit_transform hK hd hr small hz]

theorem common_hit_laws (h : Bounds J f K c d) (q : Bounds P g K c d)
    (hK : 0 < K) (hd : 0 < d) (hr : 0 < r) (small : r < c * Real.exp (-(K*d))) :
    hit J d r = hit P d r := by
  have := h.hit_probability hK hd hr small
  have := q.hit_probability hK hd hr small
  exact ltVal_ext (h.hit_positive hK hd hr small) (q.hit_positive hK hd hr small)
    (common_hit_transforms h q hK hd hr small)

theorem common_law (h : Bounds J f K c d) (q : Bounds P g K c d)
    (hK : 0 < K) (hc : 0 < c) (hd : 0 < d) :
    ∃ V : Measure ℝ, IsProbabilityMeasure V ∧ (∀ᵐ x ∂V, 0 < x) ∧
      Reaches J V ∧ Reaches P V := by
  obtain ⟨r,hr,small⟩ := exists_between (show 0 < c * Real.exp (-(K*d)) by positivity)
  refine ⟨_,h.hit_probability hK hd hr small,h.hit_positive hK hd hr small,
    h.reaches hK hd hr small,?_⟩
  rw [common_hit_laws h q hK hd hr small]
  exact q.reaches hK hd hr small

end RenewalSymmetry.Hazard
