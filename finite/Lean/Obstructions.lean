module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Endpoint dominance and the one-point obstruction

A configuration is an element of a measurable space X with an observable size.
A Poisson process is described by its count probabilities and the common laws
of positions conditional on the count. No particular encoding of X is needed.
-/
open MeasureTheory Set Filter Real

noncomputable section
namespace FinitePoissonSplitting

def mass (a : ℝ) (n : ℕ) : ℝ := exp (-a) * a ^ n / n.factorial

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {ν : ℕ → Measure X}
  {N : X → ℕ} {A B : X → X} {a b : ℝ}

/-- The position law on the event of size n. All three laws use the same ν. -/
def Law (μ : Measure X) (ν : ℕ → Measure X) (N : X → ℕ) (T : X → X) (a : ℝ) :=
  ∀ n (D : Set X), MeasurableSet D →
    μ.real {x | N (T x) = n ∧ T x ∈ D} = mass a n * (ν n).real D

/-- Only the consequences of partitioning used below are required. -/
structure Split (μ : Measure X) (ν : ℕ → Measure X) (N : X → ℕ)
    (A B : X → X) (a b : ℝ) : Prop where
  ma : 0 < a
  mb : 0 < b
  size : Measurable N
  left : Measurable A
  right : Measurable B
  total : ∀ x, N x = N (A x) + N (B x)
  allA : ∀ x, N (B x) = 0 → A x = x
  allB : ∀ x, N (A x) = 0 → B x = x
  input : Law μ ν N id (a + b)
  outA : Law μ ν N A a
  outB : Law μ ν N B b

lemma Split.swap (h : Split μ ν N A B a b) : Split μ ν N B A b a where
  ma := h.mb
  mb := h.ma
  size := h.size
  left := h.right
  right := h.left
  total x := (h.total x).trans (Nat.add_comm ..)
  allA := h.allB
  allB := h.allA
  input := by rw [add_comm b a]; exact h.input
  outA := h.outB
  outB := h.outA

def Counts (μ : Measure X) (Y : X → ℕ) (a : ℝ) :=
  ∀ n, μ.real {x | Y x = n} = mass a n

lemma Law.counts [∀ i, IsProbabilityMeasure (ν i)] {T : X → X} (h : Law μ ν N T a) : Counts μ (N ∘ T) a := by
  intro n
  simpa [Function.comp_def] using h n univ MeasurableSet.univ

variable [IsProbabilityMeasure μ]

/-- If the whole-input density exceeds the target density then the entire
input of that size goes to A only on a null set. -/
theorem Split.endpoint_null (h : Split μ ν N A B a b) {n : ℕ}
    (gt : mass a n < mass (a+b) n) :
    μ {x | N x = n ∧ N (B x) = 0} = 0 := by
  let D := {x | N (B x) = 0}
  have md : MeasurableSet D := measurableSet_eq_fun (h.size.comp h.right) measurable_const
  have sub : {x | N (id x) = n ∧ id x ∈ D} ⊆ {x | N (A x) = n ∧ A x ∈ D} := by
    intro x hx
    change N (A x) = n ∧ A x ∈ D
    rw [h.allA x hx.2]
    exact hx
  have le := measureReal_mono (μ := μ) sub
  rw [h.input n D md, h.outA n D md] at le
  have z : (ν n).real D = 0 :=
    le_antisymm (le_of_not_gt fun pos => (mul_lt_mul_of_pos_right gt pos).not_ge le)
      measureReal_nonneg
  apply (measureReal_eq_zero_iff (μ := μ) (by finiteness)).mp
  change μ.real {x | N (id x) = n ∧ id x ∈ D} = 0
  rw [h.input n D md, z, mul_zero]

/-- A countable collection of excluded whole inputs. -/
theorem Split.above_null (h : Split μ ν N A B a b) {k : ℕ}
    (gt : ∀ i ≥ k, mass a i < mass (a+b) i) :
    μ {x | k ≤ N x ∧ N (B x) = 0} = 0 := by
  have z := measure_iUnion_null (μ := μ) (s := fun i : ℕ =>
    {x | N x = k+i ∧ N (B x) = 0}) (fun i => h.endpoint_null (gt (k+i) (by omega)))
  refine measure_mono_null ?_ z
  intro x hx
  exact mem_iUnion.mpr ⟨N x - k, (Nat.add_sub_of_le hx.1).symm, hx.2⟩

def tail (μ : Measure X) (Y : X → ℕ) (k : ℕ) := μ.real {x | k ≤ Y x}

/-- A separate part of the singletons is compulsory on each indicated row. -/
theorem Split.compulsory (h : Split μ ν N A B a b) {i : ℕ}
    (gt : ∀ n ≥ i, mass a n < mass (a+b) n) :
    max (tail μ (N ∘ A) i - tail μ N (i+2)) 0 ≤
    μ.real {x | N (A x) = i ∧ N (B x) = 1} := by
  have sub : {x | i ≤ N (A x)} ⊆ {x | i+2 ≤ N x} ∪
      {x | N (A x) = i ∧ N (B x) = 1} ∪ {x | i ≤ N x ∧ N (B x) = 0} := by
    intro x hx
    have := h.total x
    simp only [mem_ofPred_eq, mem_union] at hx ⊢
    omega
  have z := (measureReal_eq_zero_iff (μ := μ) (by finiteness)).mpr (h.above_null gt)
  have le := (measureReal_mono (μ := μ) sub).trans (measureReal_union_le ..)
  rw [z, add_zero] at le
  refine max_le ?_ measureReal_nonneg
  rw [sub_le_iff_le_add', tail, tail]
  exact le.trans (measureReal_union_le ..)

/-- Beyond the logarithmic cutoff the whole input costs too much. -/
def cutoff (a b : ℝ) := ⌊b / log (1+b/a)⌋₊

theorem mass_gt (ha : 0 < a) (hb : 0 < b) {i : ℕ}
    (hi : cutoff a b < i) : mass a i < mass (a+b) i := by
  have l : 0 < log (1+b/a) := log_pos (by linarith [div_pos hb ha])
  have w := (div_lt_iff₀ l).mp ((Nat.floor_lt (div_pos hb l).le).mp hi)
  have v := exp_lt_exp.mpr w
  rw [exp_natCast_mul, exp_log (by positivity)] at v
  have f : 0 < (i.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos i
  have d : 0 < exp (-(a+b)) * a^i / (i.factorial : ℝ) := by positivity
  convert mul_lt_mul_of_pos_left v d using 1
  · rw [mass, div_mul_eq_mul_div, mul_right_comm, ← exp_add]
    ring_nf
  · have t : a+b = a*(1+b/a) := by field_simp
    rw [mass, div_mul_eq_mul_div, mul_assoc, ← mul_pow, ← t]

variable [∀ i, IsProbabilityMeasure (ν i)]

/-- The one-point obstruction, valid at every pair of intensities.
The sum is over all natural numbers, starting with K+1. -/
theorem Split.one_point (h : Split μ ν N A B a b) :
    let k := cutoff a b + 1
    let f := fun i => max (tail μ (N ∘ A) (k+i) - tail μ N (k+i+2)) 0
    Summable f ∧ (∑' i, f i) ≤ b * exp (-b) := by
  let k := cutoff a b + 1
  let f := fun i => max (tail μ (N ∘ A) (k+i) - tail μ N (k+i+2)) 0
  let E := fun i => {x | N (A x) = k+i ∧ N (B x) = 1}
  have bound (s : Finset ℕ) : ∑ i ∈ s, f i ≤ b * exp (-b) := by
    have hd : (s : Set ℕ).PairwiseDisjoint E := by
      intro i _ j _ hij
      refine disjoint_left.mpr ?_
      intro x hx hy
      exact hij (Nat.add_left_cancel (hx.1.symm.trans hy.1))
    have hm (i : ℕ) (_ : i ∈ s) : MeasurableSet (E i) :=
      (measurableSet_eq_fun (h.size.comp h.left) measurable_const).inter
        (measurableSet_eq_fun (h.size.comp h.right) measurable_const)
    have sub : (⋃ i ∈ s, E i) ⊆ {x | N (B x) = 1} := by
      intro x hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      obtain ⟨_, he⟩ := mem_iUnion.mp hi
      exact he.2
    calc
      _ ≤ ∑ i ∈ s, μ.real (E i) :=
        Finset.sum_le_sum fun i _ =>
          h.compulsory fun n hn => mass_gt h.ma h.mb (by unfold k at hn; omega)
      _ = μ.real (⋃ i ∈ s, E i) := (measureReal_biUnion_finset hd hm).symm
      _ ≤ μ.real {x | N (B x) = 1} := measureReal_mono sub
      _ = b * exp (-b) := by
        change μ.real {x | (N ∘ B) x = 1} = _
        rw [h.outB.counts]
        simp [mass, mul_comm]
  have sm : Summable f := summable_of_sum_le (fun _ => le_max_right _ _) bound
  exact ⟨sm, sm.tsum_le_of_sum_le bound⟩

/-- Short inputs cannot have whole outputs of size at least three. -/
theorem cutoff_lt (ha : 0 < a) (hb : 0 < b) (hlt : a + b < 3) :
    cutoff a b < 3 := by
  have hp : 0 < log (1+b/a) := log_pos (by linarith [div_pos hb ha])
  have hn : a/(a+b) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hl := log_lt_sub_one_of_pos (div_pos ha (add_pos ha hb)) hn.ne
  have eq : a/(a+b) = (1+b/a)⁻¹ := by field_simp
  have dj : a/(a+b)+b/(a+b) = 1 := by field_simp
  rw [eq, log_inv] at hl
  rw [eq] at dj
  have lb : b/(a+b) < log (1+b/a) := by linarith
  have last : b < (a+b) * log (1+b/a) :=
    (div_lt_iff₀' (by positivity)).mp lb
  apply (Nat.floor_lt (div_pos hb hp).le).mpr
  norm_num
  exact (div_lt_iff₀ hp).mpr (last.trans (mul_lt_mul_of_pos_right hlt hp))

def evenEvent (Y : X → ℕ) : Set X := {x | Y x % 2 = 0}

lemma evenEvent_meas {Y : X → ℕ} (m : Measurable Y) : MeasurableSet (evenEvent Y) :=
  m (show MeasurableSet {n : ℕ | n % 2 = 0} from Set.to_countable _ |>.measurableSet)

lemma Counts.parity_mass {Y : X → ℕ} (d : Counts μ Y a) (m : Measurable Y) :
    μ.real (evenEvent Y) = exp (-a) * cosh a := by
  let E := fun n : ℕ => {x | Y x = 2*n}
  have hd : Pairwise (Function.onFun Disjoint E) := by
    intro i j hij
    refine disjoint_left.mpr ?_
    intro x hx hy
    have he : 2 * i = 2 * j := hx.symm.trans hy
    omega
  have hm (i : ℕ) : MeasurableSet (E i) := measurableSet_eq_fun m measurable_const
  have u : evenEvent Y = ⋃ i, E i := by
    ext x
    simp only [evenEvent, E, mem_ofPred_eq, mem_iUnion]
    exact ⟨fun hg => ⟨Y x / 2, by omega⟩, by rintro ⟨i, hi⟩; omega⟩
  rw [u, measureReal_def, measure_iUnion hd hm, ENNReal.tsum_toReal_eq
    (fun _ => measure_ne_top _ _), ← ((Real.hasSum_cosh a).mul_left (exp (-a))).tsum_eq]
  refine tsum_congr fun n => ?_
  change μ.real {x | Y x = 2*n} = _
  rw [d, mass, mul_div_assoc]

/-- For binary events the mass of agreement determines the joint law. -/
lemma joint_even {I J : X → ℕ} (s : ∀ x, N x = I x + J x)
    (mi : Measurable I) (mj : Measurable J) :
    2 * μ.real (evenEvent I ∩ evenEvent J) =
      μ.real (evenEvent N) + μ.real (evenEvent I) + μ.real (evenEvent J) - 1 := by
  let U := evenEvent I
  let V := evenEvent J
  have mu : MeasurableSet U := evenEvent_meas mi
  have mv : MeasurableSet V := evenEvent_meas mj
  have eq : evenEvent N = (U ∩ V) ∪ (U ∪ V)ᶜ := by
    ext x
    have := s x
    simp only [evenEvent, U, V, mem_union, mem_inter_iff, mem_compl_iff, mem_ofPred_eq]
    omega
  have dis : Disjoint (U ∩ V) (U ∪ V)ᶜ :=
    disjoint_left.mpr fun x hx hn => hn (Or.inl hx.1)
  rw [eq, measureReal_union dis (mu.union mv).compl,
    measureReal_compl (mu.union mv), probReal_univ]
  have iden := measureReal_union_add_inter (μ := μ) (s := U) mv
  change 2 * μ.real (U ∩ V) = μ.real (U ∩ V) + (1 - μ.real (U ∪ V)) +
    μ.real U + μ.real V - 1
  linarith

lemma parity_product (a b : ℝ) :
    exp (-(a+b)) * cosh (a+b) + exp (-a) * cosh a + exp (-b) * cosh b - 1 =
    2 * (exp (-(a+b)) * (cosh a * cosh b)) := by
  simp only [cosh_eq, neg_add, exp_add, exp_neg]
  field_simp
  ring

/-- No assumption of independence between the output processes. -/
theorem Split.both_even (h : Split μ ν N A B a b) :
    μ.real (evenEvent (N ∘ A) ∩ evenEvent (N ∘ B)) =
      exp (-(a+b)) * (cosh a * cosh b) := by
  have e := joint_even (μ := μ) (I := N ∘ A) (J := N ∘ B) h.total (h.size.comp h.left) (h.size.comp h.right)
  have count : Counts μ N (a+b) := h.input.counts
  rw [count.parity_mass h.size, h.outA.counts.parity_mass (h.size.comp h.left),
      h.outB.counts.parity_mass (h.size.comp h.right), parity_product] at e
  linarith

theorem Split.parity_independence (h : Split μ ν N A B a b) :
    μ.real (evenEvent (N ∘ A) ∩ evenEvent (N ∘ B)) =
      μ.real (evenEvent (N ∘ A)) * μ.real (evenEvent (N ∘ B)) := by
  rw [h.both_even, h.outA.counts.parity_mass (h.size.comp h.left),
    h.outB.counts.parity_mass (h.size.comp h.right), neg_add, exp_add]
  ring

/-- Whole inputs, including the empty configuration once. -/
def ends (N : X → ℕ) (A B : X → X) :=
  {x | N (A x) = 0} ∪ {x | N (B x) = 0}

theorem Split.ends_mass (h : Split μ ν N A B a b) :
    μ.real (ends N A B) = exp (-(a+b)) * (exp a + exp b - 1) := by
  have eq : {x | N (A x) = 0} ∩ {x | N (B x) = 0} = {x | N x = 0} := by
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq]
    have := h.total x
    omega
  have ea : μ.real {x | N (A x) = 0} = mass a 0 := h.outA.counts _
  have eb : μ.real {x | N (B x) = 0} = mass b 0 := h.outB.counts _
  have en : μ.real {x | N x = 0} = mass (a+b) 0 := h.input.counts _
  have mb : MeasurableSet {x | N (B x) = 0} :=
    measurableSet_eq_fun (h.size.comp h.right) measurable_const
  have w := measureReal_union_add_inter (μ := μ) (s := {x | N (A x) = 0}) mb
  rw [eq, ea, eb, en] at w
  unfold ends
  rw [eq_sub_of_add_eq w]
  simp only [mass, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one, neg_add,
    exp_add, exp_neg]
  field_simp
  ring

/-- A useful reduction for every short-input obstruction. -/
theorem Split.bound_ends (h : Split μ ν N A B a b) (hlt : a+b < 3)
    {S : Set X} (sub : ∀ x ∈ ends N A B, N x < 3 → x ∈ S) :
    exp (-(a+b)) * (exp a + exp b - 1) ≤ μ.real S := by
  have A0 := h.above_null (k := 3) (fun _ hi =>
    mass_gt h.ma h.mb ((cutoff_lt h.ma h.mb hlt).trans_le hi))
  have B0 := h.swap.above_null (k := 3) (fun _ hi =>
    mass_gt h.mb h.ma ((cutoff_lt h.mb h.ma (by linarith)).trans_le hi))
  have incl : ends N A B ⊆ S ∪ {x | 3 ≤ N x ∧ N (B x) = 0} ∪
      {x | 3 ≤ N x ∧ N (A x) = 0} := by
    intro x hx
    by_cases low : N x < 3
    · exact Or.inl (Or.inl (sub x hx low))
    rcases hx with ha|hb
    · exact Or.inr ⟨le_of_not_gt low, ha⟩
    · exact Or.inl (Or.inr ⟨le_of_not_gt low, hb⟩)
  have az := (measureReal_eq_zero_iff (μ := μ) (by finiteness)).mpr A0
  have bz := (measureReal_eq_zero_iff (μ := μ) (by finiteness)).mpr B0
  have w := (measureReal_mono (μ := μ) incl).trans (measureReal_union_le ..)
  rw [h.ends_mass, bz, add_zero] at w
  have t := w.trans (measureReal_union_le ..)
  rwa [az, add_zero] at t

/-- The second necessary inequality at the least total intensity. -/
theorem Split.parity_obstruction (h : Split μ ν N A B a b) (hlt : a+b < 3) :
    exp a + exp b ≤ cosh a * cosh b + 1 + (a+b) := by
  have cover : ∀ x ∈ ends N A B, N x < 3 →
      x ∈ (evenEvent (N ∘ A) ∩ evenEvent (N ∘ B)) ∪ {x | N x = 1} := by
    intro x hx lt
    have := h.total x
    simp only [ends, evenEvent, Function.comp_apply, mem_union, mem_inter_iff,
      mem_ofPred_eq] at hx ⊢
    omega
  have w := (h.bound_ends hlt cover).trans (measureReal_union_le ..)
  have e : μ.real {x | N x = 1} = mass (a+b) 1 := h.input.counts _
  rw [h.both_even, e] at w
  simp only [mass, pow_one, Nat.factorial_one, Nat.cast_one, div_one] at w
  rw [← mul_add] at w
  have := le_of_mul_le_mul_left w (exp_pos _)
  linarith

/-- A two-point input is no easier to send to B than to A below total 3.
We use a lower bound on the logarithm after taking a square root. -/
lemma pair_order (ha : 0 < a) (hb : 0 < b) (ord : b ≤ a) (hlt : a+b < 3) :
    mass b 2 ≤ mass a 2 := by
  let y := Real.sqrt (a/b)
  have hy : 0 < y := Real.sqrt_pos_of_pos (by positivity)
  have y2 : y ^ 2 = a/b := Real.sq_sqrt (by positivity)
  have yb : y^2 * b = a := (eq_div_iff hb.ne').mp y2
  have one : 1 ≤ y := by
    have hsq : 1 ≤ y^2 := y2.symm ▸ (one_le_div hb).mpr ord
    nlinarith
  have poly : 3 * y * (y+1) ≤ 4 * (y^2+1) := by
    nlinarith [sq_nonneg (2*y-3)]
  have step : b * y * (y+1) ≤ 4 := by
    apply le_of_mul_le_mul_left _ (show 0 < (3 : ℝ) by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left poly hb.le]
  have diff : a-b ≤ 4 * (1 - y⁻¹) := by
    apply le_of_mul_le_mul_left _ hy
    have u := mul_le_mul_of_nonneg_right step (sub_nonneg.mpr one)
    have t : y * (4*(1-y⁻¹)) = (y-1)*4 := by field_simp
    rw [t, ← yb]
    nlinarith
  have logy := Real.one_sub_inv_le_log_of_pos hy
  have eq : log (a/b) = 2 * log y := by rw [← y2, log_pow]; norm_num
  have z : exp (-b) ≤ exp (-a) * (a/b)^2 := by
    rw [← exp_log (show 0 < (a/b)^2 by positivity), ← exp_add, exp_le_exp,
      log_pow, eq]
    norm_num
    linarith
  apply div_le_div_of_nonneg_right _ (by positivity)
  convert mul_le_mul_of_nonneg_right z (sq_nonneg b) using 1
  field_simp

theorem Split.pair_necessary (h : Split μ ν N A B a b)
    (ord : b ≤ a) (hlt : a+b < 3) : (a+b)^2 ≤ exp b * a^2 := by
  by_contra! fail
  have pA : mass a 2 < mass (a+b) 2 := by
    have e : exp (-a) = exp (-(a+b)) * exp b := by
      rw [← exp_add]; congr 1; ring
    unfold mass
    rw [e, mul_assoc]
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left fail (exp_pos _)) (by positivity)
  have pB := (pair_order h.ma h.mb ord hlt).trans_lt pA
  rw [add_comm a b] at pB
  have za := (measureReal_eq_zero_iff (μ := μ) (by finiteness)).mpr (h.endpoint_null pA)
  have zb := (measureReal_eq_zero_iff (μ := μ) (by finiteness)).mpr (h.swap.endpoint_null pB)
  have cover : ∀ x ∈ ends N A B, N x < 3 →
      x ∈ {x | N x = 0} ∪ {x | N x = 1} ∪
        {x | N x = 2 ∧ N (B x) = 0} ∪ {x | N x = 2 ∧ N (A x) = 0} := by
    intro x hx ht
    simp only [ends, mem_union, mem_ofPred_eq] at hx ⊢
    omega
  have w := (h.bound_ends hlt cover).trans (measureReal_union_le ..)
  rw [zb, add_zero] at w
  have u := w.trans (measureReal_union_le ..)
  rw [za, add_zero] at u
  have v := u.trans (measureReal_union_le ..)
  have q : Counts μ N (a+b) := h.input.counts
  rw [q, q] at v
  simp only [mass, pow_zero, pow_one, mul_one, Nat.factorial_zero,
    Nat.factorial_one, Nat.cast_one, div_one] at v
  have t : exp (-(a+b)) * (exp a + exp b - 1) ≤ exp (-(a+b)) * (1+(a+b)) := by
    rwa [mul_add, mul_one]
  have := le_of_mul_le_mul_left t (exp_pos _)
  linarith [Real.add_one_lt_exp h.ma.ne', Real.add_one_lt_exp h.mb.ne']

theorem Split.short_obstructions (h : Split μ ν N A B a b)
    (ord : b ≤ a) (hlt : a+b < 3) :
    (a+b)^2 ≤ exp b * a^2 ∧ exp a + exp b ≤ cosh a * cosh b + 1 + (a+b) :=
  ⟨h.pair_necessary ord hlt, h.parity_obstruction hlt⟩

end FinitePoissonSplitting
