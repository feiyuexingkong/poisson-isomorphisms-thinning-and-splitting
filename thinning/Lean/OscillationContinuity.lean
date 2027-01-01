module

public import OscillationBase

@[expose] public section

/-!
# Continuity in the two intensities

A likelihood-ratio lower bound suffices for a uniform Lipschitz
estimate on the Poisson measures and on the infimum over maps.
-/
open MeasureTheory Set Filter IIDCloud Real
open scoped Topology
noncomputable section
namespace EquivariantThinning
namespace TV
open Counts

variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
variable {ν : Measure S} [IsProbabilityMeasure ν]
variable {G : Set (S ≃ᵐ S)} {a b c d : ℝ}

lemma pois_ratio (ha : 0 ≤ a) (h : a ≤ b) (n : ℕ) :
    exp (a-b) * pois a n ≤ pois b n := by
  rw [pois,pois,← mul_div_assoc,← mul_assoc,← exp_add,show a-b + -a = -b by ring]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha h _)
    (exp_pos _).le) (by positivity)

lemma process_ratio (ν : Measure S) [IsProbabilityMeasure ν] (ha : 0 ≤ a) (h : a ≤ b)
    {B : Set (Cloud S)} (m : MeasurableSet B) :
    exp (a-b) * (process ν (pois a)).real B ≤ (process ν (pois b)).real B := by
  refine hasSum_le (fun n => ?_) ((process_sum ν (pois_law ha) m).mul_left _)
    (process_sum ν (pois_law (ha.trans h)) m)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (pois_ratio ha h n) measureReal_nonneg

lemma process_le_diff (ν : Measure S) [IsProbabilityMeasure ν] (ha : 0 ≤ a) (h : a ≤ b) :
    dist (process ν (pois a)) (process ν (pois b)) ≤ b-a := by
  have pa := process_probability ν (pois_law ha)
  have pb := process_probability ν (pois_law (ha.trans h))
  refine dist_le_one_side fun B m => ?_
  have l := process_ratio ν ha h m
  have e : 0 ≤ 1 - exp (a-b) := sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))
  have u := mul_le_of_le_one_right e (show (process ν (pois a)).real B ≤ 1 from
    measureReal_le_one)
  linarith only [l,u,Real.add_one_le_exp (a-b)]

theorem process_lipschitz (ν : Measure S) [IsProbabilityMeasure ν] (ha : 0 ≤ a) (hb : 0 ≤ b) :
    dist (process ν (pois a)) (process ν (pois b)) ≤ |a-b| := by
  have pa := process_probability ν (pois_law ha)
  have pb := process_probability ν (pois_law hb)
  rcases le_total a b with h|h
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
    exact process_le_diff ν ha h
  · rw [dist_symm,abs_of_nonneg (sub_nonneg.mpr h)]
    exact process_le_diff ν hb h

lemma best_compare (ν : Measure S) [IsProbabilityMeasure ν] (G : Set (S ≃ᵐ S))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    best ν G (pois a) (pois c) - best ν G (pois b) (pois d) ≤ |a-b| + |c-d| := by
  have pa := process_probability ν (pois_law ha)
  have pb := process_probability ν (pois_law hb)
  have pc := process_probability ν (pois_law hc)
  have pd := process_probability ν (pois_law hd)
  rw [sub_le_comm]
  refine le_best fun T ht => ?_
  rw [sub_le_iff_le_add]
  refine (best_le ht).trans (loss_le (pois_law ha) (pois_law hc) ht (fun B m => ?_))
  have l := (test (μ := process ν (pois a)) (ν := process ν (pois b))
    (ht.meas m)).trans (process_lipschitz ν ha hb)
  have u := (test_rev (μ := process ν (pois c)) (ν := process ν (pois d)) m).trans
    (process_lipschitz ν hc hd)
  have e := test_loss (η := ν) (pois_law hb) (pois_law hd) ht m
  linarith only [l,u,e]

theorem best_lipschitz (ν : Measure S) [IsProbabilityMeasure ν] (G : Set (S ≃ᵐ S))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    |best ν G (pois a) (pois c) - best ν G (pois b) (pois d)| ≤ |a-b| + |c-d| := by
  rw [abs_le]
  constructor
  · have l := best_compare ν G hb ha hd hc
    rw [abs_sub_comm b,abs_sub_comm d] at l
    linarith only [l]
  · exact best_compare ν G ha hb hc hd

lemma endpoint_continuous (ν : Measure S) [IsProbabilityMeasure ν] (G : Set (S ≃ᵐ S))
    (ha : 0 < a) : ContinuousAt (fun x => best ν G (pois x) (pois (U x))) a := by
  have u : ContinuousAt U a := by
    unfold U
    exact continuousAt_id.sub ((continuousAt_const.add continuousAt_id).log
      (show (1:ℝ) + a ≠ 0 by positivity))
  have e : Tendsto (fun x : ℝ => |x-a| + |U x-U a|) (𝓝 a) (𝓝 0) := by
    simpa using (((tendsto_id (α := ℝ) (x := 𝓝 a)).sub_const a).abs.add
      (u.tendsto.sub_const (U a)).abs)
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => _root_.dist_nonneg) ?_ e
  filter_upwards [lt_mem_nhds ha] with x hx
  rw [Real.dist_eq]
  exact best_lipschitz ν G hx.le ha.le (U_nonneg hx.le) (U_nonneg ha.le)

theorem gain_continuous (ν : Measure S) [IsProbabilityMeasure ν] (G : Set (S ≃ᵐ S)) :
    ContinuousOn (gain ν G) (Ioi 0) := by
  intro a ha
  have h : 0 < a := ha
  apply ContinuousAt.continuousWithinAt
  have p : ContinuousAt (fun x => tau ν G * pois x 2) a := by
    simp only [pois_two]
    fun_prop
  exact (p.sub (endpoint_continuous ν G h)).div (continuousAt_id.pow 3)
    (pow_ne_zero _ h.ne')

end TV
end EquivariantThinning
