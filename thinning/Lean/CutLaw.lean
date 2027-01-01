module

public import OrderedCuts

@[expose] public section

/-!
# Joint law in one permutation interval
-/
open MeasureTheory Set Filter
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Tori
namespace Family
open Cube EquivariantThinning.Ordering IIDCloud

variable {I S : Type*} [Fintype I] [MeasurableSpace S]
variable (F : Family I S)

namespace Source

variable {F} {m : ℕ} (R : F.Source m)

def kept (σ : P (m+1)) (x : Fin (m+1) → S) := perm σ x ∘ Fin.succ

lemma kept_meas (σ : P (m+1)) : Measurable (kept (S := S) σ) :=
  Measurable.of_eval fun i => measurable_pi_apply (σ i.succ)

omit [MeasurableSpace S] in
lemma kept_blind (σ : P (m+1)) (A : Set (Fin m → S)) :
    Blind (σ 0) (kept σ ⁻¹' A) := by
  intro x y h
  have e : kept σ x = kept σ y := funext fun i => h _ (σ.injective.ne (Fin.succ_ne_zero i))
  rw [mem_preimage,mem_preimage,e]

lemma region_law [MeasurableEq S] (l : Fin (m+1) → I) (σ : P (m+1)) {t : ℝ}
    (lo : 0 ≤ t) (hi : t ≤ 1) {A : Set (Fin m → S)} (a : MeasurableSet A) :
    (iid F.law (m+1)).real (R.region l σ t ∩ kept σ ⁻¹' A) =
      R.mass l σ * t * (iid F.law (m+1)).real (F.cell l ∩ kept σ ⁻¹' A) := by
  by_cases e : R.mass l σ = 0
  · have h : R.region l σ t = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      exact fun _ p => (R.region_pos p).ne' e
    simp [e,h]
  · have q : R.startAt l σ ≤ R.startAt l σ + R.mass l σ * t :=
      le_add_of_nonneg_right (mul_nonneg (R.mass_nonneg _ _) lo)
    have b : R.startAt l σ + R.mass l σ * t ≤ 1 :=
      le_trans (by gcongr; exact mul_le_of_le_one_right (R.mass_nonneg _ _) hi) (R.start_bound l σ)
    rw [region,(R.cond l).interval (R.start_nonneg _ _) q b (a.preimage (kept_meas σ))
      (R.mass_active e) (kept_blind σ A),add_sub_cancel_left]

end Source

end Family
end Tori
end EquivariantThinning
