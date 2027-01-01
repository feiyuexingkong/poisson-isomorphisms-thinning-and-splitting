module

public import OrderKernel

@[expose] public section

/-!
# Removing the auxiliary sorted order by permutation averaging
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

variable [MeasurableEq S]

include R in
lemma cover {H : Set (Fin (m+1) → S)} (a : MeasurableSet H) :
    ∑ σ : P (m+1), (iid F.law (m+1)).real
      (perm σ⁻¹ ⁻¹' chamber (m+1) F.sortEntry ∩ H) = (iid F.law (m+1)).real H := by
  let D := chamber (m+1) F.sortEntry
  let L := fun σ : P (m+1) => perm σ⁻¹ ⁻¹' D ∩ H
  have h := R.arcs.domain (m+1)
  have d : Pairwise (Function.onFun Disjoint L) := by
    intro σ τ ne
    exact disjoint_left.mpr fun x p q => ne (inv_injective (h.unique x _ _ p.1 q.1))
  have l (σ) : MeasurableSet (L σ) := (h.meas.preimage (meas_perm _)).inter a
  have e : (⋃ σ, L σ) =ᵐ[iid F.law (m+1)] H := by
    filter_upwards [h.full] with x k
    obtain ⟨π,p⟩ := k
    refine ⟨fun t => (mem_iUnion.mp t).elim fun _ b => b.2,fun t => mem_iUnion.mpr ⟨π⁻¹,?_,t⟩⟩
    rwa [mem_preimage,inv_inv]
  exact (measureReal_iUnion_fintype d l).symm.trans (measureReal_congr e)

lemma permuted_cell (σ : P (m+1)) (l : Fin (m+1) → I)
    {A : Set (Fin m → S)} (a : MeasurableSet A) :
    (iid F.law (m+1)).real (F.cell l ∩ kept σ ⁻¹' A) =
    (iid F.law (m+1)).real (perm σ⁻¹ ⁻¹' chamber (m+1) F.sortEntry ∩
      (F.row (perm σ l) ∩ kept 1 ⁻¹' A)) := by
  have m := ((chamber_meas F.sort_meas).preimage (meas_perm σ⁻¹)).inter
    ((F.row_meas (perm σ l)).inter (a.preimage (kept_meas 1)))
  rw [← (mp_perm F.law σ).measureReal_preimage m.nullMeasurableSet]
  apply congrArg
  ext x
  have e : perm σ x ∈ F.row (perm σ l) ↔ x ∈ F.row l := by
    change perm σ (F.labels x) = perm σ l ↔ F.labels x = l
    refine ⟨fun h => ?_,fun h => by rw [h]⟩
    simpa only [perm_perm,mul_inv_cancel,perm_one] using congrArg (perm σ⁻¹) h
  simp only [mem_preimage,mem_inter_iff,cell,e,perm_perm,mul_inv_cancel,perm_one]
  change (_ ∧ _) ∧ _ ↔ _ ∧ _ ∧ kept σ x ∈ A
  tauto

lemma permuted_sum {A : Set (Fin m → S)} (a : MeasurableSet A) (σ : P (m+1)) :
    ∑ l, R.density (perm σ l) * (iid F.law (m+1)).real (F.cell l ∩ kept σ ⁻¹' A) =
    ∑ l, R.density l * (iid F.law (m+1)).real
      (perm σ⁻¹ ⁻¹' chamber (m+1) F.sortEntry ∩ (F.row l ∩ kept 1 ⁻¹' A)) := by
  let e := σ.symm.arrowCongr (Equiv.refl I)
  conv_rhs => rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [permuted_cell σ l a]
  rfl

lemma carrier_law {A : Set (Fin m → S)} (a : MeasurableSet A) :
    ∑ σ : P (m+1), ∑ l, R.density (perm σ l) *
        (iid F.law (m+1)).real (F.cell l ∩ kept σ ⁻¹' A) =
      (iid F.law m).real A := by
  simp only [R.permuted_sum a]
  rw [Finset.sum_comm,← R.density_law a]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.mul_sum,R.cover ((F.row_meas _).inter (a.preimage (kept_meas _)))]

end Source

end Family
end Tori
end EquivariantThinning
