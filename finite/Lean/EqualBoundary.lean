module

public import PoissonTails
public import CriticalPoint

@[expose] public section

/-! # Endpoint capacities and the excluded interval on the diagonal -/
open MeasureTheory Real Filter Set
noncomputable section
namespace FinitePoissonSplitting

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {ν : ℕ → Measure X} [∀ i, IsProbabilityMeasure (ν i)]
  {N : X → ℕ} {A B : X → X} {a b : ℝ}

theorem Counts.below {Y : X → ℕ} (q : Counts μ Y a) (m : Measurable Y) (k : ℕ) :
    μ.real {x | Y x < k} =
      exp (-a) * ∑ i ∈ Finset.range k, expTerm a i := by
  have t := q.poissonTail_eq m k
  rw [poissonTail_finite, tail] at t
  have c : {x | Y x < k} = {x | k ≤ Y x}ᶜ := by ext; simp
  have d : MeasurableSet {x | k ≤ Y x} :=
    m (show MeasurableSet {n : ℕ | k ≤ n} from (Set.to_countable _).measurableSet)
  rw [c, measureReal_compl d, probReal_univ, t, sub_sub_cancel, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mass_eq _ _

/-- The two empty outputs count the empty input exactly once. -/
theorem Split.ends_capacity (h : Split μ ν N A B a b) {k : ℕ}
    (ka : cutoff a b < k) (kb : cutoff b a < k) :
    exp a + exp b - 1 ≤ ∑ i ∈ Finset.range k, expTerm (a+b) i := by
  have za := h.above_null (k := k) (fun _ hi => mass_gt h.ma h.mb (ka.trans_le hi))
  have zb := h.swap.above_null (k := k) (fun _ hi => mass_gt h.mb h.ma (kb.trans_le hi))
  have s : ends N A B ⊆ {x | N x < k} ∪ {x | k ≤ N x ∧ N (B x) = 0} ∪
      {x | k ≤ N x ∧ N (A x) = 0} := by
    intro x hx
    simp only [ends, mem_union, mem_ofPred_eq] at hx ⊢
    omega
  have u := (measureReal_mono (μ := μ) s).trans (measureReal_union_le ..)
  rw [(measureReal_eq_zero_iff (μ := μ) (by finiteness)).mpr zb, add_zero] at u
  have v := u.trans (measureReal_union_le ..)
  have q : Counts μ N (a+b) := h.input.counts
  rw [h.ends_mass, q.below h.size, (measureReal_eq_zero_iff (μ := μ) (by finiteness)).mpr za,
    add_zero] at v
  exact le_of_mul_le_mul_left v (exp_pos _)

/-- Empty B must come from the inputs on which A can take the whole set. -/
theorem Split.side_capacity (h : Split μ ν N A B a b) {k : ℕ}
    (ka : cutoff a b < k) :
    exp a ≤ ∑ i ∈ Finset.range k, expTerm (a+b) i := by
  have za := h.above_null (k := k) (fun _ hi => mass_gt h.ma h.mb (ka.trans_le hi))
  have s : {x | N (B x) = 0} ⊆ {x | N x < k} ∪ {x | k ≤ N x ∧ N (B x) = 0} := by
    intro x hx
    exact (lt_or_ge (N x) k).imp_right fun hi => ⟨hi,hx⟩
  have u := (measureReal_mono (μ := μ) s).trans (measureReal_union_le ..)
  have q : Counts μ N (a+b) := h.input.counts
  have eb : μ.real {x | N (B x) = 0} = mass b 0 := h.outB.counts _
  rw [eb, q.below h.size, (measureReal_eq_zero_iff (μ := μ) (by finiteness)).mpr za,
    add_zero, mass_eq, expTerm_zero, mul_one] at u
  apply le_of_mul_le_mul_left _ (exp_pos (-(a+b)))
  rw [← exp_add, show -(a+b)+a = -b by ring]
  exact u

theorem Split.cutoff_pos (h : Split μ ν N A B a b) : 1 ≤ cutoff a b := by
  by_contra! ht
  have u := h.side_capacity ht
  simp only [Finset.sum_range_one, expTerm_zero] at u
  exact (one_lt_exp_iff.mpr h.ma).not_ge u

theorem Split.pair_cutoff (h : Split μ ν N A B a b) :
    2 ≤ cutoff a b ∨ 2 ≤ cutoff b a := by
  by_contra! ht
  have u := h.ends_capacity ht.1 ht.2
  norm_num [Finset.sum_range_succ] at u
  linarith [Real.add_one_lt_exp h.ma.ne', Real.add_one_lt_exp h.mb.ne']

theorem Split.third_capacity (h : Split μ ν N A B a b)
    (ka : cutoff a b < 3) (kb : cutoff b a < 3) :
    exp a + exp b ≤ 2 + (a+b) + (a+b)^2/2 := by
  have u := h.ends_capacity ka kb
  norm_num [Finset.sum_range_succ, expTerm, Nat.factorial] at u
  linarith

def squareRemainder (x : ℝ) := (exp x - 1 - x) / x^2

theorem squareRemainder_series {x : ℝ} (hx : 0 < x) :
    HasSum (fun i : ℕ => x^i / (i+2).factorial) (squareRemainder x) := by
  have h : HasSum (fun i : ℕ => expTerm x (i+2)) (exp x - 1 - x) := by
    rw [hasSum_nat_add_iff]
    rw [show exp x - 1 - x + ∑ i ∈ Finset.range 2, expTerm x i = exp x by
      norm_num [Finset.sum_range_succ]]
    exact expTerm_hasSum _
  refine (h.div_const (x^2)).congr_fun fun i => ?_
  rw [expTerm, pow_add]
  field_simp

theorem squareRemainder_mono : StrictMonoOn squareRemainder (Ioi 0) := by
  intro x hx y hy hxy
  have sx := squareRemainder_series hx
  have sy := squareRemainder_series hy
  rw [← sx.tsum_eq, ← sy.tsum_eq]
  exact Summable.tsum_lt_tsum (i := 1)
    (fun i => div_le_div_of_nonneg_right (pow_le_pow_left₀ hx.le hxy.le i) (by positivity))
    (by simp only [pow_one]; exact div_lt_div_of_pos_right hxy (by positivity))
    sx.summable sy.summable

theorem log_two_bracket : 2/3 < log 2 ∧ log 2 < 7/10 := by
  constructor
  · rw [lt_log_iff_exp_lt (by norm_num)]
    refine (exp_bound' (by norm_num) (by norm_num) (show 0 < 5 by norm_num)).trans_lt ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · rw [log_lt_iff_lt_exp (by norm_num)]
    have h := (abs_le.mp (exp_bound (x := 7/10) (by norm_num) (show 0 < 5 by norm_num))).1
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith

theorem log_four_eq : log 4 = 2 * log 2 := by
  rw [show (4 : ℝ) = 2^2 by norm_num, log_pow]
  norm_num

theorem log_eight_eq : log 8 = 3 * log 2 := by
  rw [show (8 : ℝ) = 2^3 by norm_num, log_pow]
  norm_num

theorem below_log_four : exp (log 4) < 1 + log 4 + (log 4)^2 := by
  rw [exp_log (by norm_num), log_four_eq]
  nlinarith [log_two_bracket.1]

theorem above_log_eight : 1 + log 8 + (log 8)^2 < exp (log 8) := by
  rw [exp_log (by norm_num), log_eight_eq]
  nlinarith [log_two_bracket.1, log_two_bracket.2]

structure DiagonalRoot (c : ℝ) : Prop where
  pos : 0 < c
  eqn : exp c = 1 + c + c^2

theorem DiagonalRoot.be (p : DiagonalRoot a) : squareRemainder a = 1 := by
  have ha := p.pos
  rw [squareRemainder, p.eqn]
  field_simp
  ring

theorem DiagonalRoot.test (p : DiagonalRoot a) (hb : 0 < b) :
    exp b ≤ 1+b+b^2 ↔ b ≤ a := by
  rw [← squareRemainder_mono.le_iff_le hb p.pos, p.be, squareRemainder,
    div_le_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

theorem DiagonalRoot.unique (p : DiagonalRoot a) (q : DiagonalRoot b) : a = b :=
  squareRemainder_mono.injOn p.pos q.pos (p.be.trans q.be.symm)

theorem diagonal_root : ∃ c, DiagonalRoot c ∧ log 4 < c ∧ c < log 8 := by
  let f (x : ℝ) := exp x - (1+x+x^2)
  have s : log 4 < log 8 := log_lt_log (by norm_num) (by norm_num)
  have m : 0 < log 4 := log_pos (by norm_num)
  have c : Continuous f := continuous_exp.sub
    ((continuous_const.add continuous_id).add (continuous_id.pow 2))
  have p : f (log 4) < 0 := sub_neg.mpr below_log_four
  have q : 0 < f (log 8) := sub_pos.mpr above_log_eight
  obtain ⟨u, hu, e⟩ := intermediate_value_Icc s.le c.continuousOn ⟨p.le, q.le⟩
  exact ⟨u, ⟨m.trans_le hu.1, sub_eq_zero.mp e⟩,
    lt_of_le_of_ne hu.1 (by rintro rfl; exact p.ne e),
    lt_of_le_of_ne hu.2 (by rintro rfl; exact q.ne' e)⟩

theorem cutoff_diag (ha : 0 < a) (n : ℕ) :
    cutoff a a < n ↔ a < n * log 2 := by
  have l : 0 < log 2 := log_pos (by norm_num)
  rw [cutoff, div_self ha.ne', one_add_one_eq_two, Nat.floor_lt (div_pos ha l).le,
      div_lt_iff₀ l]

/-- The excluded region includes the whole open gap, even for an abstract
configuration space with the common conditional laws. -/
theorem Split.diagonal_necessary (h : Split μ ν N A B a a) (p : DiagonalRoot b) :
    a ∈ Icc (log 4) b ∪ Ici (log 8) := by
  have l : log 4 ≤ a := by
    have k : 2 ≤ cutoff a a := h.pair_cutoff.elim id id
    rw [log_four_eq]
    have ht := (not_congr (cutoff_diag h.ma 2)).mp (not_lt.mpr k)
    norm_num at ht
    exact ht
  by_cases ht : a < log 8
  · have ka : cutoff a a < 3 := by
      rw [cutoff_diag h.ma]
      rw [log_eight_eq] at ht
      norm_num
      exact ht
    exact Or.inl ⟨l, (p.test h.ma).mp (by linarith [h.third_capacity ka ka])⟩
  · exact Or.inr (le_of_not_gt ht)

end FinitePoissonSplitting
