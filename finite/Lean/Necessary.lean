module

public import UniformTail
public import Process

@[expose] public section

/-!
# One-point lower bounds, the exact identity and the bounded-rate limit

The expected positive parts below are integrals on the given configuration
space. The same proof applies to the two measured maps of a cloud partition.
-/
open MeasureTheory Set Real Filter
open scoped ENNReal
noncomputable section
namespace FinitePoissonSplitting

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {ν : ℕ → Measure X} [∀ i, IsProbabilityMeasure (ν i)]
  {N : X → ℕ} {A B : X → X} {a b : ℝ}

theorem positive_part_sum (a : ℝ) (k : ℕ) :
    HasSum (fun n : ℕ => max ((n:ℝ)-k) 0 * mass a n) (excess a k) := by
  have h : HasSum (fun i : ℕ => max ((↑(i+(k+1) : ℕ):ℝ)-k) 0 * mass a (i+(k+1)))
      (excess a k) := by
    refine (excess_hasSum a k).congr_fun ?_
    intro i
    rw [← Nat.add_assoc]
    push_cast
    rw [max_eq_left (by linarith [Nat.cast_nonneg (α := ℝ) i])]
    ring
  have z : (∑ i ∈ Finset.range (k+1), max ((i:ℝ)-k) 0 * mass a i) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have v : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [max_eq_right (sub_nonpos.mpr (by exact_mod_cast v)),zero_mul]
  rw [hasSum_nat_add_iff (f := fun n : ℕ => max ((n:ℝ)-k) 0 * mass a n),z,add_zero] at h
  exact h

theorem Counts.integral_excess (q : Counts μ N a) (m : Measurable N) (k : ℕ) :
    (∫ x, max ((N x:ℝ)-k) 0 ∂μ) = excess a k := by
  let f (i : ℕ) := max ((i:ℝ)-k) 0
  have mf : Measurable f := measurable_of_countable _
  have fm : Measurable (fun i => ENNReal.ofReal (f i)) := mf.ennreal_ofReal
  change (∫ x, f (N x) ∂μ) = _
  rw [integral_eq_lintegral_of_nonneg_ae (f := fun x => f (N x)) (μ := μ)
    (ae_of_all _ fun _ => le_max_right _ _)
    (mf.comp m).aestronglyMeasurable,← lintegral_map fm m,lintegral_countable',
    ENNReal.tsum_toReal_eq,← (positive_part_sum a k).tsum_eq]
  · refine tsum_congr fun i => ?_
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (show 0 ≤ f i from le_max_right _ _),
      Measure.map_apply m (measurableSet_singleton _)]
    exact congrArg (f i * ·) (q i)
  intro i
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)

theorem Split.one_point_atom (h : Split μ ν N A B a b) {i : ℕ} (l : cutoff a b < i) :
    max (-delta a b i) 0 ≤ μ.real {x | N (A x) = i ∧ N (B x) = 1} := by
  have q : Counts μ N (a+b) := h.input.counts
  have e := h.compulsory (i := i) (fun _ g => mass_gt h.ma h.mb (l.trans_le g))
  simpa only [delta,neg_sub,h.outA.counts.poissonTail_eq (h.size.comp h.left),
    q.poissonTail_eq h.size] using e

theorem Split.delta_event (h : Split μ ν N A B a b) (i : ℕ) :
    delta a b i = μ.real {x | i+2 ≤ N x} - μ.real {x | i ≤ N (A x)} := by
  have q : Counts μ N (a+b) := h.input.counts
  rw [delta,← q.poissonTail_eq h.size,← h.outA.counts.poissonTail_eq (h.size.comp h.left)]
  rfl

theorem Split.expected_identity (h : Split μ ν N A B a b) :
    let k := cutoff a b
    (∫ x, max ((N x:ℝ)-k) 0 ∂μ) - (∫ x, max ((N (A x):ℝ)-k) 0 ∂μ) -
      tail μ N (k+1) - tail μ N (k+2) + mass b 1 =
        V a b + ∑' j, max (delta a b (k+1+j)) 0 := by
  have p : Counts μ N (a+b) := h.input.counts
  have e : mass b 1 = b * exp (-b) := by rw [mass_eq,expTerm_one,mul_comm]
  have f := h.outA.counts.integral_excess (h.size.comp h.left) (cutoff a b)
  simp only [Function.comp_apply] at f
  dsimp only
  rw [p.integral_excess h.size,f,p.poissonTail_eq h.size,p.poissonTail_eq h.size,e,
    (D_sub_V h.ma h.mb).tsum_eq,show V a b + (D a b - V a b) = D a b by ring]
  rfl

/-- Proposition `prop:necessary`, including the uniform statement for arbitrary bounded b. -/
theorem Split.necessary (h : Split μ ν N A B a b) :
    (∀ i, cutoff a b < i → delta a b i =
      μ.real {x | i+2 ≤ N x} - μ.real {x | i ≤ N (A x)} ∧
      max (-delta a b i) 0 ≤ μ.real {x | N (A x) = i ∧ N (B x) = 1}) ∧
    0 ≤ V a b ∧
    D a b = V a b + ∑' j, max (delta a b (cutoff a b+1+j)) 0 ∧
    ∀ M : ℝ, 0 < M → ∀ ε : ℝ, 0 < ε → ∀ᶠ a : ℝ in atTop,
      ∀ b : ℝ, 0 < b → b ≤ M → |D a b - (b/2 + b*exp (-b) - 1)| < ε := by
  refine ⟨fun i hi => ⟨h.delta_event _,h.one_point_atom hi⟩,h.V_nonneg,?_,D_uniform⟩
  rw [(D_sub_V h.ma h.mb).tsum_eq]
  ring

end FinitePoissonSplitting
