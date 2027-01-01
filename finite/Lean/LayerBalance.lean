module

public import CellLaw

@[expose] public section

/-!
# The one-stratum balance equation

For a test of one color the count-weighted integral is the target
mass times the new bias, plus an antidiagonal sum over the cell masses
weighted by the original test integrals minus their biases.
-/
open MeasureTheory Set Filter Function IIDCloud EquivariantThinning.Cube

noncomputable section
namespace PoissonGroups

variable {S : Type*} [MeasurableSpace S] {n : ℕ} {ν : Measure S} {G : Set (S ≃ᵐ S)}
  {P Q : ℕ → ℝ} {t : Table} {L R : Side n}

def Balance (V : History ν G) (P Q : ℕ → ℝ) (t : Table)
    (u : LabelRule S n) : Prop :=
  ∀ U : Set (Cloud S), MeasurableSet U →
    P n * (∫ x, hit U (u x) ∂iid ν n) =
      Q n * bias (V n) U + diag (fun i j => t i j * (base ν U i - bias (V i) U)) n

variable [MeasurableEq S] [IsProbabilityMeasure ν] [NullSingletonClass ν]

namespace Follows
variable {A B : History ν G} {D : Decision ν G n (Slot n)}
  (h : Follows D A B P t L R) (M : Margin P Q t) (H : Partners L R)

theorem balance (hn : 1 < n) (d : LabelRule S n) {V : History ν G}
    (prev : ∀ i < n, V i = A i) (cur : V n = (h.endpoint M H).correction M hn) :
    Balance V P Q t (D.respond L d) := by
  classical
  intro U hu
  let g (i : ℕ) := base ν U i - bias (V i) U
  have one (k : Slot n) :
      P n * D.cell L U k = (if k = L.all then Q n * bias (V n) U else 0) +
        t (L.size k) (R.size k) * g (L.size k) := by
    by_cases hk : (R.size k).val = 0
    · have eq := H.eq_all hk
      subst k
      rw [h.full_cell M H hn hu,ite_eq_left rfl,L.all_size,H.all_zero]
      unfold g
      rw [cur]
      ring
    have lt : (L.size k).val < n := by
      have := H.total k
      omega
    have ne : k ≠ L.all := fun eq => hk (eq.symm ▸ H.all_zero)
    rw [ite_eq_right ne,zero_add,h.proper_cell M H hu (Nat.pos_of_ne_zero hk)]
    unfold g
    rw [prev _ lt]
  rw [D.response_integral L U d hu,Finset.mul_sum]
  simp_rw [one]
  rw [Finset.sum_add_distrib]
  have hsum := H.fold (fun i j => t i j * g i)
  rw [hsum]
  simp [g]

end Follows

omit [MeasurableEq S] [IsProbabilityMeasure ν] [NullSingletonClass ν] in
lemma diag_spike (M : Margin P Q t) {k : ℕ} (hk : k ≤ n) (mass : t k (n-k) = P n)
    (g : ℕ → ℝ) : diag (fun i j => t i j * g i) n = P n * g k := by
  have mem : k ∈ Finset.range (n+1) := Finset.mem_range.mpr (by omega)
  have hz := M.diagonal n
  rw [diag,← Finset.add_sum_erase _ _ mem,mass] at hz
  have zero : ∑ i ∈ (Finset.range (n+1)).erase k, t i (n-i) = 0 := by linarith
  rw [diag,Finset.sum_eq_single_of_mem k mem]
  · rw [mass]
  · intro i hi ne
    rw [(Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => M.nonneg _ _)).mp zero i
      (Finset.mem_erase.mpr ⟨ne,hi⟩),zero_mul]

omit [MeasurableEq S] [IsProbabilityMeasure ν] [NullSingletonClass ν] in
lemma bias_zero (U : Set (Cloud S)) :
    bias (Correction.zero ν G n) U = 0 := by simp [bias,Correction.zero]

omit [MeasurableEq S] [IsProbabilityMeasure ν] [NullSingletonClass ν] in
lemma balance_keep (M : Margin P Q t) (intact : t n 0 = P n) {V : History ν G}
    (cur : V n = Correction.zero _ _ _) : Balance V P Q t (sample (n := n)) := by
  intro U _
  rw [diag_spike M (le_refl n) (by simpa using intact),cur,bias_zero,mul_zero,zero_add,sub_zero]
  rfl

omit [MeasurableEq S] [NullSingletonClass ν] in
lemma balance_erase (M : Margin P Q t) (intact : t 0 n = P n) {V : History ν G}
    (cur : V n = Correction.zero _ _ _) :
    Balance V P Q t (fun _ : Tuple S n => (∅ : Cloud S)) := by
  intro U _
  have ze : bias (V 0) U = 0 := by simp [bias,(V 0).tiny (by decide)]
  rw [diag_spike M (Nat.zero_le n) (by simpa using intact),ze,cur,bias_zero,
    mul_zero,zero_add,sub_zero]
  simp [base,score,sample_empty]

end PoissonGroups
