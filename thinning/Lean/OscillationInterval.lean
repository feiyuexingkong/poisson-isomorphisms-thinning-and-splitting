module

public import OscillationRadii
public import OscillationContinuity

@[expose] public section

/-!
# The interval of subsequential limits

Outer bounds use both small radii in the squeeze. For the reverse bounds
the explicit inverse changes of variable realize arbitrary small masses.
-/
open MeasureTheory Set Filter IIDCloud
open scoped Topology
noncomputable section
namespace EquivariantThinning
namespace TV
open Counts EquivariantThinning.Ordering

variable {S : Type*} [MeasurableSpace S]
variable {ν : Measure S} {G : Set (S ≃ᵐ S)} {z : ℝ}

def lowerRatio (ν : Measure S) (G : Set (S ≃ᵐ S)) := liminf (fraction ν G) (𝓝[>] 0)
def upperRatio (ν : Measure S) (G : Set (S ≃ᵐ S)) := limsup (fraction ν G) (𝓝[>] 0)

lemma fraction_bounded (ν : Measure S) (G : Set (S ≃ᵐ S)) :
    IsBoundedUnder (· ≥ ·) (𝓝[>] 0) (fraction ν G) ∧
    IsBoundedUnder (· ≤ ·) (𝓝[>] 0) (fraction ν G) := by
  have h : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x := self_mem_nhdsWithin
  exact ⟨⟨0,h.mono fun _ hx => (fraction_unit ν G hx).1⟩,
    ⟨1,h.mono fun _ hx => (fraction_unit ν G hx).2⟩⟩

variable [StandardBorelSpace S] [IsProbabilityMeasure ν] [NullSingletonClass ν]
variable (hG : ∀ g ∈ G, MeasurePreserving g ν ν) (stat : PairStatistic ν G)
variable (ht : 0 < tau ν G)

include hG stat ht in
lemma gain_outer_low (hz : z < tau ν G / 4 * lowerRatio ν G) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), z < gain ν G a := by
  have c : 0 < tau ν G / 4 := by positivity
  obtain ⟨t,h1,h2⟩ := exists_between ((div_lt_iff₀' c).mpr hz)
  have lt := (div_lt_iff₀' c).mp h1
  have h := eventually_lt_of_lt_liminf h2 (fraction_bounded ν G).1
  have e : 0 < (tau ν G / 4 * t - z)/2 := by linarith
  filter_upwards [right_small (by norm_num : (0:ℝ) < 1/2),right_small e,
    (radius_right ht).eventually h] with a ha ha' a1
  have l := (gain_bracket hG stat ht ha.1 ha.2.le).1
  linarith only [l,ha'.2,mul_lt_mul_of_pos_left a1 c]

include hG stat ht in
lemma gain_outer_high (hz : tau ν G / 4 * upperRatio ν G < z) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), gain ν G a < z := by
  have c : 0 < tau ν G / 4 := by positivity
  obtain ⟨t,h1,h2⟩ := exists_between ((lt_div_iff₀' c).mpr hz)
  have lt := (lt_div_iff₀' c).mp h2
  have h := eventually_lt_of_limsup_lt h1 (fraction_bounded ν G).2
  have e : 0 < (z - tau ν G / 4 * t)/2 := by linarith
  filter_upwards [right_small (by norm_num : (0:ℝ) < 1/2),right_small e,
    (inflated_right ht).eventually h] with a ha ha' a1
  have l := (gain_bracket hG stat ht ha.1 ha.2.le).2
  linarith only [l,ha'.2,mul_lt_mul_of_pos_left a1 c]

include hG stat ht in
lemma gain_inner_low (hz : tau ν G / 4 * lowerRatio ν G < z) :
    ∃ᶠ a in 𝓝[>] (0 : ℝ), gain ν G a < z := by
  have c : 0 < tau ν G / 4 := by positivity
  obtain ⟨t,h1,h2⟩ := exists_between ((lt_div_iff₀' c).mpr hz)
  have lt := (lt_div_iff₀' c).mp h2
  have h := frequently_lt_of_liminf_lt (fraction_bounded ν G).2.isCoboundedUnder_ge h1
  have e : 0 < (z - tau ν G / 4 * t)/2 := by linarith
  intro ne
  apply h
  have r := larger_right ht
  filter_upwards [right_small zero_lt_one,r.eventually (right_small (by norm_num :
    (0:ℝ) < 1/2)),r.eventually (right_small e),r.eventually ne] with x hx ha ha' a1
  intro a2
  have l := (gain_bracket hG stat ht ha.1 ha.2.le).2
  rw [inflated_larger ht hx.1] at l
  exact a1 (by linarith only [l,ha'.2,mul_lt_mul_of_pos_left a2 c])

include hG stat ht in
lemma gain_inner_high (hz : z < tau ν G / 4 * upperRatio ν G) :
    ∃ᶠ a in 𝓝[>] (0 : ℝ), z < gain ν G a := by
  have c : 0 < tau ν G / 4 := by positivity
  obtain ⟨t,h1,h2⟩ := exists_between ((div_lt_iff₀' c).mpr hz)
  have lt := (div_lt_iff₀' c).mp h1
  have h := frequently_lt_of_lt_limsup (fraction_bounded ν G).1.isCoboundedUnder_le h2
  have e : 0 < (tau ν G / 4 * t - z)/2 := by linarith
  intro ne
  apply h
  have r := smaller_right ht
  filter_upwards [r.eventually (right_small (by norm_num : (0:ℝ) < 1/2)),
    r.eventually (right_small e),r.eventually ne] with x ha ha' a1
  intro a2
  have l := (gain_bracket hG stat ht ha.1 ha.2.le).1
  rw [radius_smaller ht] at l
  exact a1 (by linarith only [l,ha'.2,mul_lt_mul_of_pos_left a2 c])

include hG stat ht in
/-- The general interval identity of Corollary 5.6. -/
theorem gain_limits :
    rightLimits (gain ν G) =
      Icc (tau ν G / 4 * lowerRatio ν G) (tau ν G / 4 * upperRatio ν G) :=
  Set.Subset.antisymm
    (right_outer (fun _ => gain_outer_low hG stat ht) (fun _ => gain_outer_high hG stat ht))
    (right_inner (gain_continuous ν G)
      (fun _ => gain_inner_low hG stat ht) (fun _ => gain_inner_high hG stat ht))

end TV
end EquivariantThinning
