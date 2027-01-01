module

public import DeletedCarrier
public import DeletedEquiv

@[expose] public section

/-!
# The actual unlabelled deletion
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

variable [MeasurableEq S] {x : Fin (m+1) → S}

lemma V_label (κ : P (m+1)) (x) : R.V (perm κ x) = R.V x :=
  congrArg Prod.snd (R.relabel κ x)

lemma Y_label (κ : P (m+1)) (x) : R.Y (perm κ x) = R.Y x :=
  congrArg Prod.fst (R.relabel κ x)

lemma valid_kept (p : 0 < R.V x) : Function.Injective (R.Y x) ∧ sample (R.Y x) ⊆ sample x := by
  obtain ⟨a,π,z⟩ := R.Y_kept p
  have b := (a.comp π.injective).comp (Fin.succ_injective _)
  rw [z]
  refine ⟨b,?_⟩
  intro y hy
  obtain ⟨i,rfl⟩ := (mem_sample b).mp hy
  exact (mem_sample a).mpr ⟨_,rfl⟩

def eraseOne (x : Fin (m+1) → S) : Cloud S := if 0 < R.V x then sample (R.Y x) else ∅

theorem erase_row : Row F.G R.eraseOne := by
  refine ⟨Measurable.ite (measurableSet_lt measurable_const R.V_meas)
    (measurable_sample.comp R.Y_meas) measurable_const,?_,?_,?_⟩
  · intro x
    unfold eraseOne
    split
    · exact (R.valid_kept ‹_›).2
    · exact empty_subset _
  · intro κ x
    rw [eraseOne,eraseOne,R.V_label,R.Y_label]
  · intro g hg x
    change R.eraseOne (move g x) = _
    rw [eraseOne,eraseOne,R.V_stable g hg]
    split
    · rename_i h
      rw [R.Y_stable g hg h]
      exact move_sample _ _
    · exact (move_empty _).symm

lemma pos_ae : ∀ᵐ x ∂iid F.law (m+1), 0 < R.V x := by
  have e := R.joint MeasurableSet.univ zero_le_one le_rfl
  have z : (iid F.law (m+1)).real {x | 0 < R.V x} = 1 := by
    have d : {x | R.V x ∈ Ioc 0 1 ∧ R.Y x ∈ univ} = {x | 0 < R.V x} := by
      ext x
      simp [(R.unit x).2]
    rw [d] at e
    simpa [Measure.real] using e
  rw [ae_iff,show {x | ¬0 < R.V x} = {x | 0 < R.V x}ᶜ from rfl,← measureReal_eq_zero_iff]
  rw [measureReal_compl (measurableSet_lt measurable_const R.V_meas),z]
  simp [Measure.real]

end Source

end Family
end Tori
end EquivariantThinning
