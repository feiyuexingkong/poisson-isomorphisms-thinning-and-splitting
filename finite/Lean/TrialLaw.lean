module

public import CellLaw
public import PlainCode

@[expose] public section

/-!
# Deterministic implementation of a finite weighted choice

The weights in this file are unnormalized count masses. Each test of
a proper output omits at least one input coordinate.
-/
open MeasureTheory Set Filter Function IIDCloud PoissonGroups EquivariantThinning.Cube
noncomputable section
namespace FinitePoissonSplitting
namespace Trial

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} {n : ℕ} {P : ℝ}
  {L R : Side n} {U : Set (Cloud S)}

structure Batch (S : Type*) [MeasurableSpace S] (n : ℕ) (P : ℝ) where
  w : Slot n → Tuple S n → ℝ
  meas : ∀ k, Measurable (w k)
  nonneg : ∀ k x, 0 ≤ w k x
  total : ∀ x, ∑ k, ∑ π : Perm n, w k (perm π x) = num n * P
  pos : 0 < P

namespace Batch
variable (W : Batch S n P)

def weights : Weights (S := S) ∅ n (Slot n) where
  p k x := W.w k x / (num n * P)
  meas k := (W.meas k).div_const _
  stable _ _ hg := False.elim hg
  nonneg k x := div_nonneg (W.nonneg k x) (mul_pos (num_pos n) W.pos).le
  total x := by
    simp only [← Finset.sum_div,W.total,div_self (mul_pos (num_pos n) W.pos).ne']

end Batch

structure Implements (W : Batch S n P) (D : Decision ν ∅ n (Slot n)) : Prop where
  law : ∀ k π, ∀ f ∈ Tests (Fin n) S,
    num n * P * (∫ x, hit (D.D k π) x * f x ∂iid ν n) =
      ∫ x, W.w k (perm π x) * f x ∂iid ν n

theorem realize [StandardBorelSpace S] (ν : Measure S)
    [IsProbabilityMeasure ν] [NullSingletonClass ν] [NeZero n] (W : Batch S n P) :
    ∃ D : Decision ν ∅ n (Slot n), Implements W D := by
  obtain ⟨D,law⟩ := orbit_purification (plainCode ν n) W.weights (by simp)
  refine ⟨D,⟨?_⟩⟩
  intro k π f hf
  rw [law _ _ _ hf]
  simp only [Batch.weights,div_mul_eq_mul_div,integral_div,
    mul_div_cancel₀ _ (mul_pos (num_pos n) W.pos).ne']

namespace Implements
variable {W : Batch S n P} {D : Decision ν ∅ n (Slot n)} (h : Implements W D)
  [IsProbabilityMeasure ν]

include h in
theorem full_weight {k : Slot n} {u : ℝ} (hu : ∀ x, W.w k x = u)
    (f : Tuple S n → ℝ) (hf : f ∈ Tests (Fin n) S) :
    P * (∫ x, hit (D.event k) x * f x ∂iid ν n) = u * ∫ x, f x ∂iid ν n := by
  have it (π : Perm n) (_ : π ∈ Finset.univ) :
      Integrable (fun x => hit (D.D k π) x * f x) (iid ν n) :=
    integral_bdd_mul (hit_meas (D.meas _ _)) (hit_norm _) hf.1 hf.2.1
  simp_rw [D.event_sum,Finset.sum_mul]
  rw [integral_finsetSum _ it]
  have eq (π : Perm n) : num n * P * (∫ x, hit (D.D k π) x * f x ∂iid ν n) =
      u * (∫ x, f x ∂iid ν n) := by
    rw [h.law k π f hf]
    simp only [hu, integral_const_mul]
  apply mul_left_cancel₀ (num_pos n).ne'
  rw [← mul_assoc,Finset.mul_sum]
  simp only [eq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rfl

def endpoint (k : Slot n) {u : ℝ} (hu : ∀ x, W.w k x = u) (h : Implements W D) :
    Endpoint ν ∅ n P u :=
  ⟨D.event k,D.event_meas _,D.event_stable _,h.full_weight hu⟩

variable [MeasurableEq S]

include h in
theorem proper_cell (H : Partners L R) (hu : MeasurableSet U)
    (k : Slot n) (hk : 0 < (R.size k).val) :
    P * D.cell L U k = ∫ x, W.w k x * score U (x ∘ L.port k) ∂iid ν n := by
  let r (x : Tuple S n) := score U (x ∘ L.port k)
  have mr : Measurable r := (score_meas hu).comp (proj_meas _)
  have test : r ∈ Tests (Fin n) S :=
    ⟨mr,fun _ => score_bound _ _,R.port k ⟨0,hk⟩,
      proj_omits (L.port k) (fun _ => H.apart k _ _)⟩
  have mp : Measurable (fun x => W.w k x * r x) := (W.meas k).mul mr
  have e (π : Perm n) : num n * P * (∫ x, D.branch L U k π x ∂iid ν n) =
      ∫ x, W.w k x * r x ∂iid ν n := by
    change num n * P * (∫ x, hit (D.D k π) x * r (perm π x) ∂iid ν n) = _
    rw [h.law _ _ _ (test_perm test π),perm_integral mp π]
  apply mul_left_cancel₀ (num_pos n).ne'
  rw [← mul_assoc,Decision.cell,Finset.mul_sum]
  simp only [e,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rfl

include h in
theorem zero_cell (L : Side n) (hu : MeasurableSet U) (hn : 0 < n)
    (hz : ∀ x, W.w L.all x = 0) : D.cell L U L.all = 0 := by
  let E := endpoint L.all hz h
  rw [D.cell_all L _ hu]
  apply integral_eq_zero_of_ae
  filter_upwards [E.mass_null (P := fun _ => P) (t := fun _ _ => 0) hn W.pos rfl] with x hx
  change hit (D.event L.all) x = 0 at hx
  rw [hx,zero_mul]
  rfl

end Implements

end Trial
end FinitePoissonSplitting
