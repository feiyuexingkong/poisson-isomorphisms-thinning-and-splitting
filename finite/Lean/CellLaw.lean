module

public import CountMenu

@[expose] public section

/-!
# Contributions of a purified decision on a count stratum

A test of either output only sees a proper subset unless it receives the
whole input. In that exceptional case its true indicator enters the law.
-/

open MeasureTheory Set Filter Function IIDCloud EquivariantThinning.Cube

noncomputable section
namespace PoissonGroups

variable {S : Type*} [MeasurableSpace S] {n : ℕ} {ν : Measure S} {G : Set (S ≃ᵐ S)}
  {P Q : ℕ → ℝ} {t : Table} {L R : Side n}

def score (U : Set (Cloud S)) (x : Tuple S n) := hit U (sample x)

def base (ν : Measure S) (U : Set (Cloud S)) (n : ℕ) : ℝ := ∫ x, score U x ∂iid ν n

def bias (A : Correction ν G n) (U : Set (Cloud S)) :=
  ∫ x, A.v x * score U x ∂iid ν n

lemma score_meas [MeasurableEq S] {U : Set (Cloud S)} (hu : MeasurableSet U) :
    Measurable (score (n := n) U) := (hit_meas hu).comp measurable_sample

omit [MeasurableSpace S] in
lemma score_bound (U : Set (Cloud S)) (x : Tuple S n) : ‖score U x‖ ≤ 1 :=
  hit_norm _ _

namespace Decision

variable (D : Decision ν G n (Slot n)) (L : Side n) (U : Set (Cloud S))

def branch (k : Slot n) (π : Perm n) (x : Tuple S n) :=
  hit (D.D k π) x * score U (perm π x ∘ L.port k)

def cell (k : Slot n) := ∑ π, ∫ x, D.branch L U k π x ∂iid ν n

variable [MeasurableEq S] [IsProbabilityMeasure ν]

lemma branch_integrable (hu : MeasurableSet U) (k : Slot n) (π : Perm n) :
    Integrable (D.branch L U k π) (iid ν n) :=
  integral_bdd_mul (hit_meas (D.meas _ _)) (hit_norm _)
    ((score_meas hu).comp ((proj_meas _).comp (meas_perm _))) (fun _ => score_bound U _)

lemma cell_all (hu : MeasurableSet U) :
    D.cell L U L.all = ∫ x, hit (D.event L.all) x * score U x ∂iid ν n := by
  have it (π : Perm n) (_ : π ∈ Finset.univ) :
      Integrable (fun x => hit (D.D L.all π) x * score U x) (iid ν n) :=
    integral_bdd_mul (hit_meas (D.meas _ _)) (hit_norm _) (score_meas hu) (score_bound U)
  simp_rw [D.event_sum,Finset.sum_mul]
  rw [integral_finsetSum _ it]
  simp only [cell,branch,score,sample_full _ L.all_size,sample_perm]

variable [NullSingletonClass ν]

lemma response_integral (d : LabelRule S n) (hu : MeasurableSet U) :
    ∫ x, hit U (D.respond L d x) ∂iid ν n = ∑ k, D.cell L U k := by
  let F (p : Slot n × Perm n) := D.branch L U p.1 p.2
  have it (p : Slot n × Perm n) (_ : p ∈ Finset.univ) : Integrable (F p) (iid ν n) :=
    D.branch_integrable _ _ hu _ _
  calc
    _ = ∫ x, ∑ p, F p x ∂iid ν n := by
      apply integral_congr_ae
      filter_upwards [D.good_ae] with x hx
      obtain ⟨k,π,hπ⟩ := hx.2
      rw [Finset.sum_eq_single (k,π)]
      · rw [D.respond_on _ _ hx.1 hπ]
        simp only [F,branch,score,hit,indicator_of_mem hπ,one_mul]
      · rintro ⟨j,σ⟩ _ hne
        have no : x ∉ D.D j σ := fun h => hne (Prod.ext (D.unique _ _ _ _ _ h hπ).1
          (D.unique _ _ _ _ _ h hπ).2)
        simp [F,branch,hit,no]
      · simp
    _ = _ := by
      rw [integral_finsetSum _ it,Fintype.sum_prod_type]
      rfl

end Decision

namespace Follows

variable [MeasurableEq S] [IsProbabilityMeasure ν]
  {A B : History ν G} {D : Decision ν G n (Slot n)}
  (h : Follows D A B P t L R) (M : Margin P Q t) (H : Partners L R)
  {U : Set (Cloud S)}

include h H in
lemma proper_branch (hu : MeasurableSet U) {k : Slot n} (hk : 0 < (R.size k).val)
    (π : Perm n) :
    (∫ x, D.branch L U k π x ∂iid ν n) =
      price P t L R k * (base ν U (L.size k) - bias (A (L.size k)) U) := by
  let r (x : Tuple S n) := score U (x ∘ L.port k)
  have mr : Measurable r := (score_meas hu).comp (proj_meas _)
  have test : r ∈ Tests (Fin n) S :=
    ⟨mr,fun _ => score_bound _ _,R.port k ⟨0,hk⟩,
      proj_omits (L.port k) (fun _ => H.apart k _ _)⟩
  have ma : Measurable (lottery A B P t L R k) :=
    measurable_const.mul (density_meas _ _ _ _)
  have mp : Measurable (fun x => lottery A B P t L R k x * r x) := ma.mul mr
  change (∫ x, hit (D.D k π) x * r (perm π x) ∂iid ν n) = _
  rw [h.law _ _ _ (test_perm test π),perm_integral mp π]
  unfold lottery r
  simp only [mul_assoc,integral_const_mul]
  rw [density_integral _ _ (H.apart k) hk (score_meas hu) (score_bound U)]
  rfl

include h M H in
lemma proper_cell (hu : MeasurableSet U) {k : Slot n} (hk : 0 < (R.size k).val) :
    P n * D.cell L U k =
      t (L.size k) (R.size k) * (base ν U (L.size k) - bias (A (L.size k)) U) := by
  unfold Decision.cell
  simp_rw [h.proper_branch H hu hk]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hp := M.input n
  have hc := num_pos n
  unfold price num at *
  field_simp

include h M H in
lemma full_cell (hn : 1 < n) (hu : MeasurableSet U) :
    P n * D.cell L U L.all =
      t n 0 * base ν U n + (Q n - t n 0) *
        bias ((h.endpoint M H).correction M hn) U := by
  rw [D.cell_all L _ hu]
  exact (h.endpoint M H).value_integral M (by omega) (score_meas hu) (score_bound U)

end Follows

end PoissonGroups
