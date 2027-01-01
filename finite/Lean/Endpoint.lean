module

public import CountTable
public import ZeroMean

@[expose] public section

/-!
# One marginal of a count plan and its endpoint correction

For the input mass P, the target mass Q, and an actual endpoint E of
mass u, use the signed correction (P·1_E-u)/(Q-u). The gap in the count
table bounds its oscillation by one half. If the endpoint has zero mass,
the correction is zero and its actual support is null.
-/

open MeasureTheory Set Filter Function IIDCloud EquivariantThinning.Cube
open FinitePoissonSplitting Real

noncomputable section
namespace PoissonGroups

structure Margin (P Q : ℕ → ℝ) (t : Table) : Prop where
  input : ∀ n, 0 < P n
  output : ∀ i, 0 < Q i
  nonneg : ∀ i j, 0 ≤ t i j
  row : ∀ i, HasSum (t i) (Q i)
  diagonal : ∀ n, diag t n = P n
  slack : ∀ n, 0 < t n 0 → 2 * P n + t n 0 ≤ Q n

variable {P Q : ℕ → ℝ} {t : Table} {a b : ℝ} {m n : ℕ}
  {S : Type*} [MeasurableSpace S] {ν : Measure S} {G : Set (S ≃ᵐ S)}

lemma diag_covers (T : Table) (h : ∀ i j, 0 ≤ T i j) (n : ℕ) : T n 0 ≤ diag T n := by
  have u := Finset.single_le_sum (s := Finset.range (n+1)) (f := fun k => T k (n-k))
    (fun _ _ => h _ _) (show n ∈ Finset.range (n+1) from Finset.mem_range.mpr (by omega))
  simpa only [Nat.sub_self,diag] using u

lemma CountPlan.left (T : CountPlan a b m) (ha : 0 < a) (hb : 0 < b) :
    Margin (expTerm (a+b)) (fun i => exp b * expTerm a i) T.t :=
  ⟨expTerm_pos (add_pos ha hb),fun _ => mul_pos (exp_pos _) (expTerm_pos ha _),
    T.nonneg,T.row,T.diagonal,fun i hi => by
      have u := diag_covers T.t T.nonneg i
      rw [T.diagonal] at u
      linarith [T.left_slack i hi]⟩

lemma CountPlan.right (T : CountPlan a b m) (ha : 0 < a) (hb : 0 < b) :
    Margin (expTerm (a+b)) (fun i => exp a * expTerm b i) (fun i j => T.t j i) :=
  ⟨expTerm_pos (add_pos ha hb),fun _ => mul_pos (exp_pos _) (expTerm_pos hb _),
    fun _ _ => T.nonneg _ _,T.col,fun n => (diag_flip T.t n).trans (T.diagonal n),
    fun i hi => by
      have u := diag_covers (fun j k => T.t k j) (fun j k => T.nonneg k j) i
      rw [diag_flip, T.diagonal] at u
      linarith [T.right_slack i hi]⟩

/-- Cost at most one half on each side. The original factor-three
condition is sufficient for this bound, but need not be imposed. -/
structure BudgetPlan (a b : ℝ) (m : ℕ) where
  t : Table
  nonneg : ∀ i j, 0 ≤ t i j
  left : 0 < a → 0 < b → Margin (expTerm (a+b)) (fun i => exp b * expTerm a i) t
  right : 0 < a → 0 < b → Margin (expTerm (a+b)) (fun i => exp a * expTerm b i)
    (fun i j => t j i)
  intact : ∀ n, n ≤ m → t n 0 = expTerm (a+b) n
  strict : t (m+1) 0 < expTerm (a+b) (m+1)

def CountPlan.budget (T : CountPlan a b m) : BudgetPlan a b m :=
  ⟨T.t,T.nonneg,T.left,T.right,T.intact,T.strict⟩

lemma Margin.cell (M : Margin P Q t) (i j : ℕ) : t i j ≤ P (i+j) := by
  rw [← M.diagonal,diag]
  have h := Finset.single_le_sum (s := Finset.range (i+j+1)) (f := fun k => t k (i+j-k))
    (fun _ _ => M.nonneg _ _) (show i ∈ Finset.range (i+j+1) from Finset.mem_range.mpr (by omega))
  simpa using h

lemma Margin.axis (M : Margin P Q t) (n : ℕ) : t n 0 ≤ P n := by
  simpa using M.cell n 0

lemma Margin.space (M : Margin P Q t) (n : ℕ) : 0 < Q n - t n 0 := by
  rcases (M.nonneg n 0).eq_or_lt with hz|hp
  · rw [← hz,sub_zero]
    exact M.output _
  linarith [M.slack n hp,M.axis n,M.input n]

/-- The point set on which all points go to one particular output. -/
structure Endpoint (ν : Measure S) (G : Set (S ≃ᵐ S)) (n : ℕ) (p u : ℝ) where
  E : Set (Tuple S n)
  meas : MeasurableSet E
  stable : Stable G E
  law : ∀ f ∈ Tests (Fin n) S,
    p * (∫ x, hit E x * f x ∂iid ν n) = u * ∫ x, f x ∂iid ν n

namespace Endpoint

variable (M : Margin P Q t) (B : Endpoint ν G n (P n) (t n 0))

def value (x : Tuple S n) : ℝ :=
  if 0 < t n 0 then (P n * hit B.E x - t n 0) / (Q n - t n 0) else 0

lemma value_meas : Measurable (B.value (Q := Q)) := by
  unfold value
  split
  · exact ((measurable_const.mul (hit_meas B.meas)).sub_const _).div_const _
  · exact measurable_const

lemma value_stable : Invariant G (B.value (Q := Q)) := by
  intro g hg x
  by_cases hx : x ∈ B.E
  · simp [value,hit,hx,(B.stable g hg x).mpr hx]
  · simp [value,hit,hx,mt (B.stable g hg x).mp hx]

include M in
lemma value_bound (x : Tuple S n) : ‖B.value (Q := Q) x‖ ≤ 1 := by
  unfold value
  split
  · next hp =>
    obtain ⟨hx,hy⟩ := hit_bounds B.E x
    rw [Real.norm_eq_abs,abs_le]
    exact ⟨(le_div_iff₀ (M.space n)).mpr (by nlinarith [M.slack n hp,M.axis n,M.input n]),
      (div_le_iff₀ (M.space n)).mpr (by nlinarith [M.slack n hp,M.input n])⟩
  · simp

include M in
lemma value_osc (x y : Tuple S n) : B.value (Q := Q) x - B.value (Q := Q) y ≤ 1/2 := by
  unfold value
  split
  · next hp =>
    rw [← sub_div,div_le_iff₀ (M.space n)]
    nlinarith [M.slack n hp,M.axis n,M.input n,(hit_bounds B.E x).2,(hit_bounds B.E y).1]
  · norm_num

variable [IsProbabilityMeasure ν]

lemma mass_null (hn : 0 < n) (hp : 0 < P n) (hz : t n 0 = 0) :
    ∀ᵐ x ∂iid ν n, hit B.E x = 0 := by
  have law := B.law (fun _ => 1)
    ⟨measurable_const,fun _ => by simp,⟨0,hn⟩,fun _ _ _ => rfl⟩
  simp only [mul_one,hz,zero_mul] at law
  have hi := EquivariantThinning.Boxes.int_bdd (μ := iid ν n) (hit_meas B.meas) (hit_norm _)
  exact (integral_eq_zero_iff_of_nonneg (fun x => (hit_bounds B.E x).1) hi).mp
    ((mul_eq_zero.mp law).resolve_left hp.ne')

include M in
lemma value_integral (hn : 0 < n) {f : Tuple S n → ℝ}
    (mf : Measurable f) (bf : ∀ x, ‖f x‖ ≤ 1) :
    P n * (∫ x, hit B.E x * f x ∂iid ν n) =
      t n 0 * (∫ x, f x ∂iid ν n) +
        (Q n - t n 0) * ∫ x, B.value (Q := Q) x * f x ∂iid ν n := by
  have eq : (fun x => P n * (hit B.E x * f x) - t n 0 * f x) =ᵐ[iid ν n]
      fun x => (Q n - t n 0) * (B.value (Q := Q) x * f x) := by
    rcases (M.nonneg n 0).eq_or_lt with hz | hpos
    · filter_upwards [B.mass_null hn (M.input n) hz.symm] with x hx
      simp [value,hx,← hz]
    filter_upwards with x
    simp only [value,ite_eq_left hpos]
    have hp := M.space n
    field_simp
  have it := integral_bdd_mul (μ := iid ν n) (hit_meas B.meas) (hit_norm _) mf bf
  have it' := EquivariantThinning.Boxes.int_bdd (μ := iid ν n) mf bf
  have h := integral_congr_ae eq
  rw [integral_sub (it.const_mul _) (it'.const_mul _),integral_const_mul,
    integral_const_mul,integral_const_mul] at h
  linarith

def correction (M : Margin P Q t) (hn : 1 < n) : Correction ν G n where
  v := B.value (Q := Q)
  meas := B.value_meas
  stable := B.value_stable
  bound := B.value_bound M
  osc := B.value_osc M
  tiny h := (hn.not_ge h).elim
  law f hf := by
    have h := B.value_integral M (by omega) hf.1 hf.2.1
    have hz := B.law f hf
    exact (mul_eq_zero.mp (show (Q n - t n 0) *
      (∫ x, B.value (Q := Q) x * f x ∂iid ν n) = 0 by linarith)).resolve_left (M.space n).ne'

end Endpoint

end PoissonGroups
