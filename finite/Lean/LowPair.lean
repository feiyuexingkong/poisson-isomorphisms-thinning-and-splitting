module

public import LowOne

@[expose] public section

/-! # A symmetric binary test supported on red-blue pairs -/
open MeasureTheory Set Filter Function IIDCloud PoissonGroups EquivariantThinning.Cube
noncomputable section
namespace FinitePoissonSplitting
namespace Minimum
open Trial

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} {a b t r q : ℝ}
  {n : ℕ}

structure Contact (M : Region ν r) (q : ℝ) where
  E : Set (Tuple S 2)
  meas : MeasurableSet E
  symm : ∀ π : Perm 2, ∀ z, perm π z ∈ E ↔ z ∈ E
  mixed : ∀ z ∈ E, M.mix 0 1 z = 1
  lo : 0 ≤ q
  hi : q ≤ 1
  law : ∀ f ∈ Tests (Fin 2) S,
    (∫ z, hit E z * f z ∂iid ν 2) = q * ∫ z, M.mix 0 1 z * f z ∂iid ν 2

namespace Contact

variable {M : Region ν r} (C : Contact M q)

def view (e : Port 2 n) (z : Tuple S n) := hit C.E (z ∘ e)

lemma view_meas (e : Port 2 n) : Measurable (C.view e) :=
  (hit_meas C.meas).comp (proj_meas _)

lemma view_values (e : Port 2 n) (z : Tuple S n) : C.view e z = 0 ∨ C.view e z = 1 := by
  by_cases h : z ∘ e ∈ C.E <;> simp [view,hit,h]

lemma view_bounds (e : Port 2 n) (z : Tuple S n) : 0 ≤ C.view e z ∧ C.view e z ≤ 1 :=
  hit_bounds _ _

lemma view_norm (e : Port 2 n) (z : Tuple S n) : ‖C.view e z‖ ≤ 1 := hit_norm _ _

lemma view_mixed (e : Port 2 n) (z : Tuple S n) :
    C.view e z = 0 ∨ M.mix (e 0) (e 1) z = 1 := by
  by_cases h : z ∘ e ∈ C.E
  · exact Or.inr (C.mixed _ h)
  · exact Or.inl (by simp [view,hit,h])

lemma view_flip (e : Port 2 n) (z : Tuple S n) (π : Perm n)
    (h0 : π (e 0) = e 1) (h1 : π (e 1) = e 0) :
    C.view e (perm π z) = C.view e z := by
  have w : perm π z ∘ e = perm (Equiv.swap 0 1) (z ∘ e) := by
    funext i
    fin_cases i
    · exact congrArg z h0
    · exact congrArg z h1
  rw [view,view,w]
  by_cases h : z ∘ e ∈ C.E
  · simp [hit,h,(C.symm (Equiv.swap 0 1) (z ∘ e)).mpr h]
  · simp [hit,h,mt (C.symm (Equiv.swap 0 1) (z ∘ e)).mp h]

def bias (m : ℝ) (U : Set (Cloud S)) :=
  (∫ z, hit C.E z * score U z ∂iid ν 2) - m * base ν U 2

variable [IsProbabilityMeasure ν]

def center : Correction ν ∅ 2 where
  v z := (hit C.E z - q*M.mix 0 1 z)/4
  meas := ((hit_meas C.meas).sub (measurable_const.mul (M.mix_meas 0 1))).div_const 4
  stable := by intro _ hg; exact False.elim hg
  bound z := by
    have v := M.mix_bounds 0 1 z
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith [hit_bounds C.E z,mul_nonneg C.lo v.1,
      mul_le_mul C.hi v.2 v.1 zero_le_one]
  osc z z' := by
    have v := M.mix_bounds 0 1 z
    have v' := M.mix_bounds 0 1 z'
    linarith [hit_bounds C.E z,hit_bounds C.E z',mul_nonneg C.lo v.1,
      mul_le_mul C.hi v'.2 v'.1 zero_le_one]
  tiny h := by omega
  law f hf := by
    have it := integral_bdd_mul (μ := iid ν 2) (hit_meas C.meas) (hit_norm _) hf.1 hf.2.1
    have ip := integral_bdd_mul (μ := iid ν 2) (M.mix_meas 0 1) (M.mix_norm _ _) hf.1 hf.2.1
    simp only [div_mul_eq_mul_div,sub_mul,mul_assoc]
    rw [integral_div,integral_sub it (ip.const_mul _),integral_const_mul,C.law f hf]
    ring

lemma hidden (e : Port 2 n) {i : Fin 2} {f : Tuple S n → ℝ}
    (mf : Measurable f) (bf : ∀ z, ‖f z‖ ≤ 1) (o : Omits (e i) f) :
    (∫ z, C.view e z * f z ∂iid ν n) =
      q * ∫ z, M.mix (e 0) (e 1) z * f z ∂iid ν n := by
  have v := C.center.forget e mf bf o
  change (∫ z, (C.view e z - q*M.mix (e 0) (e 1) z)/4 * f z ∂iid ν n) = 0 at v
  have it := integral_bdd_mul (μ := iid ν n) (C.view_meas e) (C.view_norm e) mf bf
  have ip := integral_bdd_mul (μ := iid ν n) (M.mix_meas (e 0) (e 1)) (M.mix_norm _ _) mf bf
  simp only [div_mul_eq_mul_div,sub_mul,mul_assoc] at v
  rw [integral_div,integral_sub it (ip.const_mul _),integral_const_mul] at v
  linarith

lemma seen [MeasurableEq S] (e : Port 2 n) {U : Set (Cloud S)} (hu : MeasurableSet U) (m : ℝ) :
    Moment (iid ν n) (fun z => score U (z ∘ e)) (C.view e)
      (m*base ν U 2 + C.bias m U) := by
  refine ⟨integral_bdd_mul (C.view_meas _) (C.view_norm _)
    ((score_meas hu).comp (proj_meas _)) (fun _ => score_bound _ _),?_⟩
  have v := Correction.proj_integral (ν := ν) e ((hit_meas C.meas).mul (score_meas hu))
  exact v.trans (by simp only [Pi.mul_apply,bias]; ring)

end Contact
end Minimum
end FinitePoissonSplitting
