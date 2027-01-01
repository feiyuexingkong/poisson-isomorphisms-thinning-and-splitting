module

public import ProfileComparison
public import SmallIntensity

@[expose] public section

/-!
# Uniform pair profile at low intensity

There is no assumption on the pair statistic, transitivity or the
obstruction. The explicit error estimate implies the uniform O(λ)
statement for every family of actions.
-/
open MeasureTheory Set Filter IIDCloud
noncomputable section
namespace EquivariantThinning
namespace TV
open Counts Necessity

variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
variable {ν : Measure S} [IsProbabilityMeasure ν] [NullSingletonClass ν]
variable {G : Set (S ≃ᵐ S)} {p q r : Counts.Seq} {s t a : ℝ}

omit [NullSingletonClass ν] in
lemma binary_dist_le (ν : Measure S) [IsProbabilityMeasure ν]
    (hq : Law q) (hs : 0 ≤ s) (hs' : s ≤ 1) (h : s ≤ q 1) :
    dist (process ν (binary s)) (process ν q) ≤ 1 - q 0 - s := by
  have b := process_probability ν (binary_law hs hs')
  have d := process_probability ν hq
  have nonneg : 0 ≤ 1 - q 0 - s := by
    have c := before_bound hq.nonneg hq.total 2
    simp only [before_succ,before_zero,zero_add] at c
    linarith
  refine dist_le_one_side fun B m => ?_
  have x := process_lower ν hq m 2
  simp only [before_succ,before_zero,zero_add] at x
  have y := mul_le_of_le_one_right nonneg (show pointProb ν 0 B ≤ 1 from measureReal_le_one)
  have z := mul_le_mul_of_nonneg_right h (show 0 ≤ pointProb ν 1 B from measureReal_nonneg)
  rw [binary_prob ν hs hs' m]
  linarith only [x,y,z]

theorem binary_dist (ν : Measure S) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (hq : Law q) (hs : 0 ≤ s) (hs' : s ≤ 1) (h : s ≤ q 1) :
    dist (process ν (binary s)) (process ν q) = 1 - q 0 - s := by
  have b := process_probability ν (binary_law hs hs')
  have d := process_probability ν hq
  refine le_antisymm (binary_dist_le ν hq hs hs' h) ?_
  have k := test (μ := process ν (binary s)) (ν := process ν q) (small_meas S 1)
  rw [cdf ν (binary_law hs hs'),cdf ν hq] at k
  simp only [before_succ,before_zero,zero_add,binary] at k
  linarith only [k]

omit [NullSingletonClass ν] in
lemma best_triangle (ν : Measure S) [IsProbabilityMeasure ν] (G : Set (S ≃ᵐ S))
    (hp : Law p) (hq : Law q) (hr : Law r) :
    best ν G p r ≤ best ν G p q + dist (process ν q) (process ν r) := by
  have a := process_probability ν hq
  have b := process_probability ν hr
  rw [← sub_le_iff_le_add]
  refine le_best fun T ht => ?_
  have c := out_prob ν hp ht
  rw [sub_le_iff_le_add]
  exact (best_le ht).trans (triangle _ _ _)

omit [NullSingletonClass ν] in
theorem profile_bounds (ν : Measure S) [IsProbabilityMeasure ν] (G : Set (S ≃ᵐ S))
    (ha : 0 < a) (ha' : a ≤ 1) (lo : 0 ≤ t) (hi : t ≤ 1) :
    (1 - t * a / 2) * (pois a 2 * pairBest ν G t - tail (pois a) 3) - error a t ≤
        best ν G (pois a) (pois (t * U a)) ∧
    best ν G (pois a) (pois (t * U a)) ≤ pois a 2 * pairBest ν G t + error a t := by
  have hp := pois_law ha.le
  have hq := pois_law (mul_nonneg lo (U_nonneg ha.le))
  have pos := pair_pos ha
  have hs := mul_nonneg lo pos.le
  have hs' := (mul_le_of_le_one_left pos.le hi).trans (Law_le_one hp 2)
  have hr := binary_law hs hs'
  have mp := process_probability ν hq
  have mr := process_probability ν hr
  have d := binary_dist_le ν hq hs hs' (reference_le ha.le lo hi)
  rw [pois_zero] at d
  change dist (process ν (binary (t * pois a 2))) (process ν (pois (t * U a))) ≤ error a t at d
  constructor
  · have r0 : 0 ≤ t * a / 2 := by positivity
    have r1 : t * a / 2 ≤ 1 := by linarith [mul_le_of_le_one_left ha.le hi]
    have lower : (1 - t * a / 2) * (pois a 2 * pairBest ν G t - tail (pois a) 3) ≤
        best ν G (pois a) (binary (t * pois a 2)) :=
      le_best fun _ ht => lower_comparison hp ht pos lo hi r0 r1 (pair_ratio _ _)
    have l := best_triangle ν G hp hq hr
    rw [dist_symm (process ν (pois (t*U a)))] at l
    exact sub_le_iff_le_add.mpr (lower.trans (l.trans (add_le_add le_rfl d)))
  · exact (best_triangle ν G hp hr hq).trans
      (add_le_add (upper_comparison hp pos lo hi) d)

omit [NullSingletonClass ν] in
/-- A concrete action-independent constant for the asymptotic formula. -/
theorem profile_uniform (ν : Measure S) [IsProbabilityMeasure ν] (G : Set (S ≃ᵐ S))
    (ha : 0 < a) (ha' : a ≤ 1) (lo : 0 ≤ t) (hi : t ≤ 1) :
    |best ν G (pois a) (pois (t * U a)) / pois a 2 - pairBest ν G t| ≤ 9 * a := by
  obtain ⟨left,right⟩ := profile_bounds ν G ha ha' lo hi
  have hp := pois_law ha.le
  have pos := pair_pos ha
  have e := error_upper ha.le ha' lo hi
  have h := tail_bound ha.le ha'
  have u := mul_nonneg (mul_nonneg lo ha.le) (tail_nonneg hp 3)
  have b := mul_le_mul_of_nonneg_left (pairBest_le_one ν G lo hi)
    (mul_nonneg (mul_nonneg lo ha.le) pos.le)
  have v := mul_le_mul_of_nonneg_right (mul_le_of_le_one_left ha.le hi) pos.le
  have k := mul_pos ha pos
  rw [abs_le,le_sub_iff_add_le,le_div_iff₀ pos,sub_le_iff_le_add,div_le_iff₀ pos]
  constructor <;> linarith only [left,right,e,h,u,b,v,k]

end TV
end EquivariantThinning
