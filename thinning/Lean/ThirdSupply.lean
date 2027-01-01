module

public import SingletonPrice
public import ThirdEstimate

@[expose] public section

/-!
# How much supply is lost by reserving singleton inputs?

For counts at least two a reserved set of mass k suppresses at most
k² of the mass of that row. The two-point obstruction is accounted for
separately by maximal coverage.
-/
open MeasureTheory Set Filter IIDCloud
noncomputable section
namespace EquivariantThinning
namespace TV
open Counts EquivariantThinning.Ordering

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} [IsProbabilityMeasure ν]
variable {p : Counts.Seq} {G : Set (S ≃ᵐ S)} {D : Set (S × S)} {K : Set S}
variable {s τ : ℝ}

def highMass (p : Counts.Seq) (n : ℕ) := if 2 ≤ n then p n else 0

def fullMass (p : Counts.Seq) (τ : ℝ) (n : ℕ) :=
  highMass p n - if n = 2 then τ * p 2 else 0

lemma sum_highMass (hp : Law p) : HasSum (highMass p) (tail p 2) := by
  have a : HasSum (fun i => if i < 2 then p i else 0) (before p 2) := by
    have h : before p 2 = before (fun i => if i < 2 then p i else 0) 2 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [ite_eq_left (Finset.mem_range.mp hi)]
    rw [h]
    exact hasSum_sum_of_ne_finset_zero fun i hi => ite_eq_right (mt Finset.mem_range.mpr hi)
  refine (hp.total.sub a).congr_fun ?_
  intro i
  rcases lt_or_ge i 2 with e|e
  · simp [highMass,e,e.not_ge]
  · simp [highMass,e,e.not_gt]

lemma sum_fullMass (hp : Law p) (τ : ℝ) :
    HasSum (fullMass p τ) (tail p 2 - τ * p 2) :=
  (sum_highMass hp).sub (hasSum_ite_eq _ _)

lemma available_deficit (hd : Maximal ν G D) (m : MeasurableSet K) :
    0 ≤ 1 - tau ν G - available ν D K ∧
    1 - tau ν G - available ν D K ≤ ν.real K ^ 2 := by
  have a : 1 - tau ν G = (ν.prod ν).real (covered D) := by
    rw [tau_maximal hd,measureReal_compl (covered_meas hd.1.1),
      show (ν.prod ν).real univ = 1 by simp [Measure.real],sub_sub_cancel]
  have e : (ν.prod ν).real (covered D ∩ K ×ˢ K) + available ν D K =
      (ν.prod ν).real (covered D) := measureReal_inter_add_sdiff (m.prod m)
  rw [a,← e,add_sub_cancel_right]
  refine ⟨measureReal_nonneg,?_⟩
  rw [sq,← measureReal_prod_prod]
  exact measureReal_mono inter_subset_right

lemma row_deficit (hp : Law p) (hd : Maximal ν G D) (m : MeasurableSet K)
    (n : ℕ) :
    0 ≤ fullMass p (tau ν G) n - p n * capacity ν D K n ∧
    fullMass p (tau ν G) n - p n * capacity ν D K n ≤ highMass p n * ν.real K ^ 2 := by
  rcases n with _|(_|(_|n))
  · simp [fullMass,highMass,capacity]
  · simp [fullMass,highMass,capacity]
  · have z := available_deficit hd m
    have a := mul_nonneg (hp.nonneg 2) z.1
    have b := mul_le_mul_of_nonneg_left z.2 (hp.nonneg 2)
    simp only [fullMass,highMass,le_refl,ite_true,capacity]
    constructor <;> linarith only [a,b]
  · have h : ν.real K ^ (n+3) ≤ ν.real K ^ 2 :=
      pow_le_pow_of_le_one measureReal_nonneg measureReal_le_one (by omega)
    have a := mul_nonneg (hp.nonneg (n+3)) (pow_nonneg
      (show 0 ≤ ν.real K from measureReal_nonneg) (n+3))
    have b := mul_le_mul_of_nonneg_left h (hp.nonneg (n+3))
    have l : 2 ≤ n+3 := by omega
    have ne : n+3 ≠ 2 := by omega
    simp only [fullMass,highMass,l,ne,ite_true,ite_false,capacity]
    constructor <;> linarith only [a,b]

lemma supply_bracket (hp : Law p) (hd : Maximal ν G D) (m : MeasurableSet K) :
    0 ≤ tail p 2 - tau ν G * p 2 - supply ν p D K ∧
    tail p 2 - tau ν G * p 2 - supply ν p D K ≤ tail p 2 * ν.real K ^ 2 := by
  have a := (sum_fullMass hp (tau ν G)).sub (supply_sum ν hp D K)
  exact ⟨hasSum_le (fun n => (row_deficit hp hd m n).1) hasSum_zero a,
    hasSum_le (fun n => (row_deficit hp hd m n).2) a
      ((sum_highMass hp).mul_right _)⟩

def candidate (p : Counts.Seq) (s τ k : ℝ) :=
  k * (p 1 - s) + max (shortfall p s τ - p 1 * k) 0

lemma cost_bracket (hp : Law p) (hd : Maximal ν G D) (m : MeasurableSet K) (s : ℝ) :
    candidate p s (tau ν G) (ν.real K) ≤ cost ν p D s K ∧
    cost ν p D s K ≤ candidate p s (tau ν G) (ν.real K) + tail p 2 * ν.real K ^ 2 := by
  obtain ⟨a,b⟩ := supply_bracket hp hd m
  rw [tail_two] at a b ⊢
  unfold candidate shortfall cost
  rw [add_max,add_zero]
  constructor
  · exact max_le (le_max_of_le_right (by linarith only [a])) (le_max_left _ _)
  · rw [max_add]
    have h : 0 ≤ (1 - p 0 - p 1) * ν.real K ^ 2 := by
      rw [← tail_two]
      exact mul_nonneg (tail_nonneg hp _) (sq_nonneg _)
    exact max_le (le_max_of_le_right (by linarith only [h]))
      (le_max_of_le_left (by linarith only [b]))

end TV
end EquivariantThinning
