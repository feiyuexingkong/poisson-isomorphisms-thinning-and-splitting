module

public import RareBand
public import OscillationRadii

@[expose] public section

/-!
# Arbitrarily late obstructions and the endpoint asymptotic
-/
open MeasureTheory Set Filter IIDCloud
open scoped Classical
noncomputable section
namespace EquivariantThinning.Tori.Late.Cycle
open Cube EquivariantThinning.Ordering Repair

variable {p n : ℕ} [Fact p.Prime] {S : Type*} [MeasurableSpace S]
open Family Counts TV CircleRows
namespace Density
variable (D : Density)

open Real
open scoped Topology
variable {a : ℝ}

lemma endpoint_ratio (p : ℕ) [Fact p.Prime] (d : D.a ≤ 1/4) (h : 0 < a) (u : a ≤ 1) :
    best (D.law p) (D.group p) (pois a) (pois (U a)) / (D.a * a / p)^p =
      exp (-a) - exp (-(U a)) * (U a / a)^p := by
  have m := D.lo
  have s : 0 < (p:ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have k : 0 < (D.a * a / p)^p := by positivity
  have e : (D.a * U a / p) / (D.a * a / p) = U a / a := by field_simp
  rw [D.endpoint_value p d h u,mul_sub,← D.E_prob p h.le,← D.E_prob p (U_nonneg h.le),E,
    stratum_prob _ h.le,stratum_prob _ (U_nonneg h.le),rare_mass,rare_mass,sub_div,
    mul_div_cancel_right₀ _ k.ne',mul_div_assoc,← div_pow,e]

lemma endpoint_estimate (p : ℕ) [Fact p.Prime] (d : D.a ≤ 1/4) (h : 0 < a) (u : a ≤ 1) :
    |best (D.law p) (D.group p) (pois a) (pois (U a)) / (D.a * a / p)^p - 1| ≤ 2*a := by
  have l := U_nonneg h.le
  have v := div_nonneg l h.le
  have q : U a / a ≤ a := (div_le_iff₀ h).mpr (by nlinarith only [U_upper h.le,sq_nonneg a])
  have e : exp (-(U a)) * (U a / a)^p ≤ a :=
    (mul_le_of_le_one_left (pow_nonneg v p) (exp_le_one_iff.mpr (neg_nonpos.mpr l))).trans
      (le_trans (pow_le_of_le_one v (q.trans u) (Fact.out : p.Prime).pos.ne') q)
  rw [D.endpoint_ratio p d h u,abs_le]
  constructor
  · linarith only [e,add_one_le_exp (-a)]
  linarith only [h,exp_le_one_iff.mpr (neg_nonpos.mpr h.le),mul_nonneg (exp_pos (-(U a))).le
    (pow_nonneg v p)]

theorem endpoint_limit (p : ℕ) [Fact p.Prime] (d : D.a ≤ 1/4) :
    Tendsto (fun a => best (D.law p) (D.group p) (pois a) (pois (U a)) / (D.a * a / p)^p)
      (𝓝[>] 0) (𝓝 1) := by
  refine Metric.tendsto_nhds.mpr fun ε h => ?_
  filter_upwards [right_small (lt_min zero_lt_one (show 0 < ε/2 by positivity))] with a ha
  rw [Real.dist_eq]
  exact (D.endpoint_estimate p d ha.1 (lt_min_iff.mp ha.2).1.le).trans_lt
    (by linarith only [(lt_min_iff.mp ha.2).2])

theorem late (hp : 2 < p) (m : D.a ≤ 1 / 2^(p-1)) :
    (∀ n, 1 ≤ n → n < p → ∀ v : Fin n → ℝ, (∀ i, 0 ≤ v i) → (∑ i, v i = 1) →
      ∃ T, Thinning (D.group p) T ∧ ∀ B, MeasurableSet B →
        pointProb (D.law p) n (T ⁻¹' B) = ∑ i, v i * pointProb (D.law p) i B) ∧
    (∀ r q, Law r → Law q → (∀ n, p ≤ n → r n = 0) →
      (Feasible (D.law p) (D.group p) r q ↔ Feasible (D.law p) ∅ r q)) ∧
    (MeasurableSet (D.E p) ∧ 0 < pointProb (D.law p) p (D.E p) ∧
      ∀ T, Thinning (D.group p) T → (∀ C ∈ D.E p, T C = ∅) ∨ (∀ C ∈ D.E p, T C = C)) ∧
    (∀ a, 0 < a → a ≤ 1 →
      {b ∈ Ico 0 a | Feasible (D.law p) (D.group p) (pois a) (pois b)} =
        Icc 0 (a - log (1 + a + (D.a * a / p)^p))) ∧
    (∀ t, 0 ≤ t → t ≤ 1 → pairBest (D.law p) (D.group p) t = 0) ∧
    ¬ Universal (D.law p) (D.group p) := by
  have d : D.a ≤ 1/4 := by
    have e : (2:ℝ)^2 ≤ 2^(p-1) := pow_le_pow_right₀ (by norm_num) (by omega)
    exact m.trans (one_div_le_one_div_of_le (by norm_num) (by norm_num at e; exact e))
  exact ⟨fun _ h l _ => D.below_prime m h l,fun _ _ => D.below_prime_all m,D.obstruction _,
    fun _ => D.late_band p d,fun _ => D.zero_profile hp m,D.not_universal p d⟩

end Density
end EquivariantThinning.Tori.Late.Cycle
