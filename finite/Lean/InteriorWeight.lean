module

public import CriticalData
public import RampMass

@[expose] public section

/-! # A normalized interior weight on the input coordinate -/
open MeasureTheory Set Filter Function Real PoissonGroups
open scoped Topology
noncomputable section
namespace FinitePoissonSplitting
namespace Closing


def ramp (a : ℝ) (K n : ℕ) :=
  max 0 (min 1 (min (1-500*((a-n)/a)) (((K:ℝ)-n-5)/10000000)))
def core (a : ℝ) (K n : ℕ) := mass a n * ramp a K n
def volume (a : ℝ) (K : ℕ) := ∑' n, core a K n

variable {a b : ℝ} {K M R n : ℕ}

lemma ramp_ge (a : ℝ) (K n) : 0 ≤ ramp a K n := le_max_left ..
lemma ramp_le (a : ℝ) (K n) : ramp a K n ≤ 1 :=
  max_le zero_le_one (min_le_left ..)

lemma core_ge (ha : 0 ≤ a) (K n) : 0 ≤ core a K n :=
  mul_nonneg (mass_nonneg ha _) (ramp_ge ..)
lemma core_sum (ha : 0 ≤ a) (K : ℕ) : HasSum (core a K) (volume a K) :=
  (Summable.of_nonneg_of_le (core_ge ha K) (fun i =>
    mul_le_of_le_one_right (mass_nonneg ha i) (ramp_le _ _ _)) (mass_summable a)).hasSum

lemma ramp_active (ha : 0 < a) (e : 0 < ramp a K n) :
    998/1000*a < n ∧ n+5 < K := by
  rw [ramp,lt_max_iff,or_iff_right (lt_irrefl _),lt_min_iff,lt_min_iff] at e
  have t : (a-n)/a < 1/500 := by linarith [e.2.1]
  have u : (n:ℝ)+5 < K := by linarith [e.2.2]
  exact ⟨by linarith [(div_lt_iff₀ ha).mp t],by exact_mod_cast u⟩

lemma ramp_off (ha : 0 < a) (e : K ≤ n+5) : ramp a K n = 0 :=
  le_antisymm (not_lt.mp fun q => e.not_gt (ramp_active ha q).2) (ramp_ge ..)

lemma ramp_zero (ha : 0 < a) (K : ℕ) (e : (n:ℝ) ≤ 998/1000*a) : ramp a K n = 0 :=
  le_antisymm (not_lt.mp fun q => e.not_gt (ramp_active ha q).1) (ramp_ge ..)

namespace Band
variable (h : Band a b K)
include h

lemma ramp_change (n : ℕ) : |ramp a K (n+1) - ramp a K n| ≤ 1/10000000 := by
  unfold ramp
  apply (abs_max_sub_max_le_max ..).trans
  refine max_le (by norm_num) ((abs_min_sub_min_le_max ..).trans ?_)
  refine max_le (by norm_num) ((abs_min_sub_min_le_max ..).trans ?_)
  push_cast
  apply max_le
  · rw [show 1-500*((a-((n:ℝ)+1))/a) - (1-500*((a-n)/a)) = 500/a by ring,
      abs_of_pos (div_pos (by norm_num) h.pa),div_le_iff₀ h.pa]
    linarith [h.large]
  · rw [abs_le]
    constructor <;> linarith

lemma ramp_mid (hn : n+10000005 ≤ K) :
    1-500*(1-(n:ℝ)/a) ≤ ramp a K n := by
  have m : (n:ℝ)+10000005 ≤ K := by exact_mod_cast hn
  have p := h.pa
  refine le_trans ?_ (le_max_right ..)
  have e : (n:ℝ)/a ≤ 1 := (div_le_one p).mpr (by linarith [h.key.2,h.high])
  refine le_min (by linarith) (le_min ?_ (by linarith))
  rw [show (a-(n:ℝ))/a = 1-n/a by field_simp]

lemma core_bound (hn : n+10000005 ≤ K) :
    1-poissonTail a (n+1)-500*mass a n ≤ volume a K := by
  have s := core_sum h.pa.le K
  have e : (∑ i ∈ Finset.range (n+1), (mass a i - 500*(mass a i - mass a i*((i:ℝ)/a)))) ≤
      ∑ i ∈ Finset.range (n+1),core a K i := by
    apply Finset.sum_le_sum
    intro i hi
    have w := h.ramp_mid (n := i) (by have := Finset.mem_range.mp hi;omega)
    unfold core
    linarith [mul_le_mul_of_nonneg_left w (mass_nonneg h.pa.le i)]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,
    Completion.shifted_first h.pa] at e
  have k := s.summable.sum_le_tsum (Finset.range (n+1)) (fun j _ => core_ge h.pa.le K j)
  rw [s.tsum_eq] at k
  linarith [poissonTail_finite a (n+1),poissonTail_succ a n]

end Band

end Closing
end FinitePoissonSplitting
