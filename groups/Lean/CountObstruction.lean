module

public import PoissonCounts

@[expose] public section

/-!
# A count obstruction using only the first three masses

If at most two input points always go to the same color, then a split
at small positive intensities is impossible. Inclusion-exclusion for
the two void events replaces the factorial-moment argument.
-/

open MeasureTheory Set Filter Function Real
open FinitePoissonSplitting
open scoped ENNReal

noncomputable section
namespace PoissonGroups

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def Mass (μ : Measure Ω) (N : Ω → ℕ) (a : ℝ) :=
  ∀ k : ℕ, μ.real (N ⁻¹' {k}) = Real.exp (-a) * expTerm a k

lemma mass_three {N : Ω → ℕ} (m : Measurable N) {a : ℝ} (q : Mass μ N a) :
    μ.real {w | N w ≤ 2} = Real.exp (-a) * (1+a+a^2/2) := by
  have e : {w | N w ≤ 2} = ((N ⁻¹' {0}) ∪ N ⁻¹' {1}) ∪ N ⁻¹' {2} := by
    ext w
    simp only [mem_ofPred_eq,mem_union,mem_preimage,mem_singleton_iff]
    omega
  have d1 : Disjoint (N ⁻¹' {0}) (N ⁻¹' {1}) := by
    apply Set.disjoint_left.mpr
    intro w
    simp only [mem_preimage,mem_singleton_iff]
    omega
  have d2 : Disjoint ((N ⁻¹' {0}) ∪ N ⁻¹' {1}) (N ⁻¹' {2}) := by
    apply Set.disjoint_left.mpr
    intro w
    simp only [mem_union,mem_preimage,mem_singleton_iff]
    omega
  rw [e,measureReal_union d2 (m (measurableSet_singleton _)),
    measureReal_union d1 (m (measurableSet_singleton _)),q 0,q 1,q 2]
  norm_num [expTerm,Nat.factorial]
  ring

lemma exp_cubic {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    exp x ≤ 1+x+x^2/2+x^3 := by
  have h := Real.exp_bound' h0 h1 (n := 3) (by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith [pow_nonneg h0 3]

theorem small_count_constraint {N I J : Ω → ℕ}
    (mn : Measurable N) (mj : Measurable J)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b ≤ 1)
    (q : Mass μ N (a+b)) (p : Mass μ I a) (r : Mass μ J b)
    (h0 : ∀ᵐ w ∂μ, N w = 0 → I w = 0 ∧ J w = 0)
    (h2 : ∀ᵐ w ∂μ, N w ≤ 2 → I w = 0 ∨ J w = 0) :
    a*b ≤ (a+b)^3 := by
  have zero : μ.real (N ⁻¹' {0}) ≤ μ.real (I ⁻¹' {0} ∩ J ⁻¹' {0}) :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h0)
  have two : μ.real {w | N w ≤ 2} ≤ μ.real (I ⁻¹' {0} ∪ J ⁻¹' {0}) :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h2)
  have e := add_le_add two zero
  rw [mass_three mn q,q 0,measureReal_union_add_inter (mj (measurableSet_singleton _)),
    p 0,r 0,expTerm_zero,expTerm_zero,expTerm_zero,mul_one,mul_one,mul_one] at e
  have z := mul_le_mul_of_nonneg_left e (Real.exp_pos (a+b)).le
  have e0 : exp (a+b) * exp (-(a+b)) = 1 := by rw [← Real.exp_add,add_neg_cancel,exp_zero]
  have ea : exp (a+b) * exp (-a) = exp b := by rw [← Real.exp_add]; congr 1; ring
  have eb : exp (a+b) * exp (-b) = exp a := by rw [← Real.exp_add]; congr 1; ring
  rw [mul_add (exp (a+b)) _ (exp (-(a+b))),mul_add (exp (a+b)) (exp (-a)) _,
    ← mul_assoc,e0,one_mul,ea,eb] at z
  have ca := exp_cubic ha (by linarith)
  have cb := exp_cubic hb (by linarith)
  nlinarith [mul_nonneg (sq_nonneg a) hb,mul_nonneg (sq_nonneg b) ha]

theorem small_count_obstruction {N I J : Ω → ℕ}
    (mn : Measurable N) (mj : Measurable J)
    {a b v : ℝ} (ha : 0 < a) (hb : 0 < b) (hv : 0 < v)
    (hs : (a+b) * v ≤ 1) (ht : (a+b)^3 * v < a*b)
    (q : Mass μ N ((a+b)*v)) (p : Mass μ I (a*v)) (r : Mass μ J (b*v))
    (h0 : ∀ᵐ w ∂μ, N w = 0 → I w = 0 ∧ J w = 0)
    (h2 : ∀ᵐ w ∂μ, N w ≤ 2 → I w = 0 ∨ J w = 0) :
    False := by
  rw [add_mul] at q hs
  have e := small_count_constraint mn mj (mul_pos ha hv).le (mul_pos hb hv).le hs q p r h0 h2
  rw [← add_mul,mul_pow] at e
  linarith [mul_lt_mul_of_pos_right ht (by positivity : 0 < v^2)]

namespace Config
variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S] {η : Measure S}
  {ν : Measure (Config S)} {a : ℝ}

lemma CountLaw.mass (h : CountLaw η a ν) (ha : 0 ≤ a)
    {D : Set S} (m : MeasurableSet D) (u : bounded D) : Mass ν (count D) (a * η.real D) := by
  intro k
  rw [measureReal_def,h D m u k,ENNReal.toReal_ofReal]
  exact mul_nonneg (Real.exp_pos _).le (expTerm_nonneg (mul_nonneg ha measureReal_nonneg) _)

end Config
end PoissonGroups
