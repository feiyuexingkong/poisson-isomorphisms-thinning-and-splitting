module

public import RareOrbit

@[expose] public section

/-!
# The first obstructed size and the identically zero two-point profile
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

open Necessity Pair

lemma iid_E (p : ℕ) [Fact p.Prime] :
    pointProb (D.law p) p (D.E p) = D.r p := by
  have h := D.E_prob p (u := 1) zero_le_one
  rw [process_support _ (pois_law zero_le_one) (D.E_meas p)
    (n := p) (fun _ => D.size_E),mul_comm (D.r p)] at h
  exact mul_left_cancel₀ (by unfold pois; positivity) h

theorem obstruction (p : ℕ) [Fact p.Prime] :
    MeasurableSet (D.E p) ∧ 0 < pointProb (D.law p) p (D.E p) ∧
      ∀ T, Thinning (D.group p) T → (∀ C ∈ D.E p, T C = ∅) ∨ (∀ C ∈ D.E p, T C = C) := by
  rw [iid_E]
  exact ⟨D.E_meas _,D.r_pos _,fun _ t => D.rare_decision t⟩

theorem zero_profile (hp : 2 < p) (m : D.a ≤ 1 / 2^(p-1)) {t : ℝ}
    (l : 0 ≤ t) (u : t ≤ 1) : pairBest (D.law p) (D.group p) t = 0 := by
  let v : Fin 2 → ℝ := ![1-t,t]
  have hv : ∀ i, 0 ≤ v i := by
    rw [Fin.forall_fin_two]
    exact ⟨sub_nonneg.mpr u,l⟩
  have tv : ∑ i, v i = 1 := by rw [Fin.sum_univ_two]; exact sub_add_cancel _ _
  obtain ⟨T,h,k⟩ := D.below_prime m (by decide) hp hv tv
  refine le_antisymm ((pairBest_le (limit_ok h)).trans (pairLoss_le (limit_ok h) l u ?_))
    pairBest_nonneg
  intro B b no
  let A := B ∩ {c | c.card = 1}
  have a : MeasurableSet A := b.inter (measurableSet_eq_fun measurable_card measurable_const)
  have e : limitPair T ⁻¹' B = sample ⁻¹' (T ⁻¹' A) := by
    ext x
    by_cases r : (T (sample x)).card = 1 <;> simp [A,limitPair,r,no]
  have z := k A a
  rw [Fin.sum_univ_two] at z
  change pointProb (D.law p) 2 (T ⁻¹' A) =
    (1-t)*pointProb (D.law p) 0 A + t*pointProb (D.law p) 1 A at z
  have w : single ⁻¹' A = single ⁻¹' B := by ext; simp [A]
  rw [point_empty _ (show ∅ ∉ A from fun v => no v.1),mul_zero,zero_add,pointProb_one _ a,w,
    ← pointProb_one _ b] at z
  rw [TV.mass,e,← pointProb,z,sub_self,abs_zero]

end Density

open Density

theorem first_at_prime (p : ℕ) [Fact p.Prime] (hp : 2 < p)
    {a : ℝ} (ha : 0 < a) (m : a ≤ 1 / 2^(p-1)) :
    ∃ D : Density, D.a = a ∧
      (∀ n, 1 ≤ n → n < p → ∀ v : Fin n → ℝ, (∀ i, 0 ≤ v i) → (∑ i, v i = 1) →
        ∃ T, Thinning (D.group p) T ∧ ∀ B, MeasurableSet B →
          pointProb (D.law p) n (T ⁻¹' B) = ∑ i, v i * pointProb (D.law p) i B) ∧
      (∀ r q, Law r → Law q → (∀ n, p ≤ n → r n = 0) →
        (Feasible (D.law p) (D.group p) r q ↔ Feasible (D.law p) ∅ r q)) ∧
      (MeasurableSet (D.E p) ∧ 0 < pointProb (D.law p) p (D.E p) ∧
        ∀ T, Thinning (D.group p) T → (∀ C ∈ D.E p, T C = ∅) ∨ (∀ C ∈ D.E p, T C = C)) ∧
      (∀ t, 0 ≤ t → t ≤ 1 → pairBest (D.law p) (D.group p) t = 0) := by
  have w : 1 < (2:ℝ)^(p-1) := one_lt_pow₀ (by norm_num) (by omega)
  let D : Density := ⟨a,ha,m.trans_lt ((div_lt_one (zero_lt_one.trans w)).mpr w)⟩
  exact ⟨D,rfl,(fun _ h l _ => D.below_prime m h l),(fun _ _ => D.below_prime_all m),
    D.obstruction _,fun _ => D.zero_profile hp m⟩

end EquivariantThinning.Tori.Late.Cycle
