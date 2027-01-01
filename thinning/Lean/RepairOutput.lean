module

public import RetainedCloud

@[expose] public section

/-!
# Transport of the repaired label identity to the law of all retained positions
-/
open MeasureTheory Set Filter IIDCloud
open scoped Classical
noncomputable section
namespace EquivariantThinning.Tori.Late
open Cube EquivariantThinning.Ordering Repair

variable {I S : Type*} [Fintype I] [MeasurableSpace S] {n : ℕ}
variable (F : Family I S)

variable [StandardBorelSpace S] {B : Set (Cloud S)}

omit [StandardBorelSpace S] in
lemma component_ae {P : (Fin n → S) → Prop} (m : MeasurableSet {x | P x})
    (h : ∀ᵐ x ∂iid F.law n, P x) (l : Fin n → I) : ∀ᵐ x ∂F.components l, P x := by
  have e := F.row_real l m.compl
  have z : (iid F.law n).real (F.row l ∩ {x | P x}ᶜ) = 0 :=
    (measureReal_eq_zero_iff).mpr (measure_mono_null inter_subset_right (ae_iff.mp h))
  rw [z,eq_comm,mul_eq_zero] at e
  exact ae_iff.mpr ((measureReal_eq_zero_iff).mp (e.resolve_left (F.freq_pos _).ne'))

lemma observes (h : MeasurableSet B) : Observes (event (n := n) F B) := by
  constructor
  · intro x y s e
    have z : x ∘ indices s = y ∘ indices s := funext fun i => e _ (indices_mem s i)
    rw [projection _ h,projection _ h,z]
  · intro l i j s
    let π := @Equiv.swap (Fin n) (fun _ _ => Classical.propDecidable _) i j
    have p : MeasurePreserving (perm π) (F.components l) (F.components (l ∘ π)) :=
      mp_project _ π.injective
    change event F B (l ∘ π) _ = _
    rw [event,event,← p.measureReal_preimage (h.preimage (kept_meas (swapSet i j s))).nullMeasurableSet]
    apply measureReal_congr
    filter_upwards [component_ae F measurable_injective (ae_injective F.law n) l] with x hx
    have inv (x : Fin n) : π (π x) = x := by
      let _ : DecidableEq (Fin n) := fun _ _ => Classical.propDecidable _
      exact Equiv.swap_apply_self _ _ _
    have q (k) : k ∈ (swapSet i j s).val ↔ π k ∈ s.val := by
      change k ∈ s.val.map π.toEmbedding ↔ π k ∈ s.val
      rw [Finset.mem_map]
      constructor
      · rintro ⟨x,hx,rfl⟩
        change π (π x) ∈ s.val
        rwa [inv x]
      · exact fun h => ⟨π k,h,inv k⟩
    simp only [mem_preimage,kept_perm hx π q]

def expectation (K : (Fin n → I) → Rows n → ℝ) (B : Set (Cloud S)) :=
  ∑ l, F.freq l * ∑ s, K l s * event F B l s

lemma uniform_output (v : Fin n → ℝ) (h : MeasurableSet B) :
    expectation F (fun _ => Repair.uniform v) B =
      ∑ i, v i * pointProb F.law i B := by
  rw [expectation,← uniform_sum v (fun i => pointProb F.law i B)]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [← iid_kept F.law s h,F.iid_real (h.preimage (kept_meas s)),Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => mul_left_comm _ _ _

def Matches (K : (Fin n → I) → Rows n → ℝ) (v : Fin n → ℝ) : Prop :=
  ∀ B, MeasurableSet B → expectation F K B = ∑ i, v i * pointProb F.law i B

theorem repaired_output (v : Fin n → ℝ) {K : (Fin n → I) → Rows n → ℝ}
    (k : ∀ V, Observes V →
      (∑ y, mass F.w y * ∑ r, K y r * V y r) =
        ∑ y, mass F.w y * ∑ r, Repair.uniform v r * V y r) : Matches F K v := by
  intro B h
  rw [← uniform_output F v h]
  exact k _ (observes F h)

end EquivariantThinning.Tori.Late
