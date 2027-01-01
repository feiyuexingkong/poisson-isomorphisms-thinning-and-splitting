module

public import CellLaw

@[expose] public section

/-!
# A single endpoint test seen from a proper subset

If an observed statistic omits one of the tested coordinates, its
integral against the test equals the test probability times its mean.
The statistic may depend on every other point of the complete input.
-/
open MeasureTheory Set Filter Function Real IIDCloud PoissonGroups EquivariantThinning.Cube
noncomputable section
namespace FinitePoissonSplitting
namespace Trial

variable {S : Type*} [MeasurableSpace S] {ν : Measure S}
  {m n : ℕ} {p u r : ℝ}

structure Mask (ν : Measure S) (m : ℕ) (r : ℝ) where
  E : Set (Tuple S m)
  measurable : MeasurableSet E
  size : 1 < m
  lo : 0 ≤ r
  hi : r ≤ 1
  marginal : ∀ f ∈ Tests (Fin m) S,
    ∫ x, hit E x * f x ∂iid ν m = r * ∫ x, f x ∂iid ν m

def fromEndpoint (B : Endpoint ν ∅ m p u) (hm : 1 < m) (hp : 0 < p)
    (hr : 0 ≤ u/p) (hr' : u/p ≤ 1) : Mask ν m (u/p) where
  E := B.E
  measurable := B.meas
  size := hm
  lo := hr
  hi := hr'
  marginal f hf := by
    rw [div_mul_eq_mul_div,eq_div_iff hp.ne',mul_comm]
    exact B.law f hf

namespace Mask

variable (A : Mask ν m r)

def view (e : Port m n) (x : Tuple S n) := hit A.E (x ∘ e)

lemma view_meas (e : Port m n) : Measurable (A.view e) :=
  (hit_meas A.measurable).comp (proj_meas e)

lemma view_bounds (e : Port m n) (x : Tuple S n) : 0 ≤ A.view e x ∧ A.view e x ≤ 1 :=
  hit_bounds _ _

lemma view_norm (e : Port m n) (x : Tuple S n) : ‖A.view e x‖ ≤ 1 := hit_norm _ _

def excessIntegral (U : Set (Cloud S)) :=
  (∫ x, hit A.E x * score U x ∂iid ν m) - r * base ν U m

variable [IsProbabilityMeasure ν]

def centered : Correction ν ∅ m where
  v x := (hit A.E x - r)/2
  meas := ((hit_meas A.measurable).sub_const _).div_const _
  stable := by intro g hg; exact False.elim hg
  bound x := by
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith [hit_bounds A.E x,A.lo,A.hi]
  osc x y := by linarith [hit_bounds A.E x,hit_bounds A.E y]
  tiny h := (A.size.not_ge h).elim
  law f hf := by
    have it := integral_bdd_mul (μ := iid ν m) (hit_meas A.measurable) (hit_norm _)
      hf.1 hf.2.1
    have it' := EquivariantThinning.Boxes.int_bdd (μ := iid ν m) hf.1 hf.2.1
    simp only [div_mul_eq_mul_div,sub_mul]
    rw [integral_div,integral_sub it (it'.const_mul _),integral_const_mul,A.marginal f hf]
    ring

theorem hidden_mean (e : Port m n) {f : Tuple S n → ℝ} (mf : Measurable f)
    (bf : ∀ x, ‖f x‖ ≤ 1) {i : Fin m} (hi : Omits (e i) f) :
    (∫ x, A.view e x * f x ∂iid ν n) = r * ∫ x, f x ∂iid ν n := by
  have h := A.centered.forget e mf bf hi
  change (∫ x, (A.view e x - r)/2 * f x ∂iid ν n) = 0 at h
  have it := integral_bdd_mul (μ := iid ν n) (A.view_meas e) (A.view_norm e) mf bf
  have it' := EquivariantThinning.Boxes.int_bdd (μ := iid ν n) mf bf
  simp only [div_mul_eq_mul_div,sub_mul] at h
  rw [integral_div,integral_sub it (it'.const_mul _),integral_const_mul] at h
  linarith

variable [MeasurableEq S]

theorem hidden_score (e : Port m n) {j : ℕ} (d : Port j n)
    {U : Set (Cloud S)} (hu : MeasurableSet U) {i : Fin m} (hi : ∀ a, d a ≠ e i) :
    (∫ x, A.view e x * score U (x ∘ d) ∂iid ν n) = r * base ν U j := by
  rw [A.hidden_mean e (f := fun x => score U (x ∘ d))
    ((score_meas hu).comp (proj_meas d)) (fun _ => score_bound U _)
    (proj_omits d hi),Correction.proj_integral d (score_meas hu)]
  rfl

theorem seen_score (e : Port m n) {U : Set (Cloud S)} (hu : MeasurableSet U) :
    (∫ x, A.view e x * score U (x ∘ e) ∂iid ν n) = r * base ν U m + A.excessIntegral U := by
  have h := Correction.proj_integral (ν := ν) e ((hit_meas A.measurable).mul (score_meas hu))
  change (∫ x, A.view e x * score U (x ∘ e) ∂iid ν n) =
    ∫ x, hit A.E x * score U x ∂iid ν m at h
  rw [h,excessIntegral]
  ring

end Mask

end Trial
end FinitePoissonSplitting
