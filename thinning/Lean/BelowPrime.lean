module

public import ProperLaw

@[expose] public section

/-!
# Theorem 8.1(i) for every law supported below the prime
-/
open MeasureTheory Set Filter IIDCloud
open scoped Classical
noncomputable section
namespace EquivariantThinning.Tori.Late.Cycle
open Cube EquivariantThinning.Ordering Repair

variable {p n : ℕ} [Fact p.Prime] {S : Type*} [MeasurableSpace S]

open Counts
namespace Density
variable (D : Density)

lemma size_bound (m : D.a ≤ 1 / 2^(p-1)) (np : n < p) :
    (1-(D.model p).w none) * 2^n ≤ 1 := by
  change (1-(1-D.a))*2^n ≤ 1
  rw [sub_sub_cancel]
  exact le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show n ≤ p-1 by omega)) D.lo.le)
    ((le_div_iff₀ (by positivity)).mp m)

lemma proper_row (m : D.a ≤ 1 / 2^(p-1)) (hn : 1 ≤ n) (np : n < p)
    {v : Fin n → ℝ} (hv : ∀ i, 0 ≤ v i) (tv : ∑ i, v i = 1) :
    ∃ f, Row (D.group p) f ∧ Realizes (D.law p) v f := by
  rcases hn.eq_or_lt with rfl|h
  · have s := extend_schedule hv tv
    exact ⟨_,Row.erase,realizes_of_deliver s (deliver_one s)⟩
  obtain ⟨_,u,z⟩ := D.center_rule p h hv tv
  exact (D.action p).repaired_rule (D.arcs p) h np (D.size_bound m np) hv tv u z

theorem below_prime (m : D.a ≤ 1 / 2^(p-1)) (hn : 1 ≤ n) (np : n < p)
    {v : Fin n → ℝ} (hv : ∀ i, 0 ≤ v i) (tv : ∑ i, v i = 1) :
    ∃ T, Thinning (D.group p) T ∧ ∀ B, MeasurableSet B →
      pointProb (D.law p) n (T ⁻¹' B) = ∑ i, v i * pointProb (D.law p) i B := by
  obtain ⟨f,r,k⟩ := D.proper_row m hn np hv tv
  obtain ⟨T,u,t⟩ := descend_row r
  refine ⟨T,u,fun B h => ?_⟩
  rw [pointProb,← Set.preimage_comp,t,k _ h]

theorem below_prime_all (m : D.a ≤ 1 / 2^(p-1)) {r q : Counts.Seq} (hr : Law r)
    (hq : Law q) (supp : ∀ n, p ≤ n → r n = 0) :
    Feasible (D.law p) (D.group p) r q ↔ Feasible (D.law p) ∅ r q := by
  refine ⟨feasible_mono (Set.empty_subset _),fun h => ?_⟩
  have hc := (unrestricted_iff hr hq).mp h
  let M := quantile r q
  have a : Plan r q 0 M := quantile_plan hr hq hc le_rfl zero_le_one
  apply of_rows hr hq a
  intro n
  rcases lt_or_ge (q n) (r n) with e|e
  · have pos := (hq.nonneg n).trans_lt e
    have hn : 1 ≤ n := Nat.pos_of_ne_zero (by
      rintro rfl
      exact e.not_ge (hc.zero_le hr le_rfl))
    have np : n < p := lt_of_not_ge (fun t => pos.ne' (supp n t))
    have s : Schedule n (M n) (r n) := ⟨pos,a.nonneg n,a.row n,a.drop n e⟩
    let v (i : Fin n) := M n i / r n
    have hv : ∀ i, 0 ≤ v i := fun _ => div_nonneg (s.nonneg _) pos.le
    have tv : ∑ i, v i = 1 := by unfold v; rw [← Finset.sum_div,s.sum,div_self pos.ne']
    obtain ⟨f,u,d⟩ := D.proper_row m hn np hv tv
    refine ⟨f,u,delivers_finite s.supp ?_⟩
    intro B b
    rw [d _ b,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [← mul_assoc,show r n * v i = M n i from
      mul_div_cancel₀ _ pos.ne']
  exact ⟨_,Row.keep,delivers_fixed a e⟩

end Density

end EquivariantThinning.Tori.Late.Cycle
