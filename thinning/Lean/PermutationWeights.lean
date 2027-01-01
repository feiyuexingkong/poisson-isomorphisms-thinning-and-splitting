module

public import CyclicAverage
public import RowUniform

@[expose] public section

/-!
# Choosing a deletion and an ordered list of survivors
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

def density (l : Fin (m+1) → I) := R.k (l 0) (l R.i.succ) (l R.j.succ)

def mass (l : Fin (m+1) → I) (σ : P (m+1)) := R.density (perm σ l) / size (m+1)

lemma mass_nonneg (l : Fin (m+1) → I) (σ : P (m+1)) : 0 ≤ R.mass l σ :=
  div_nonneg (R.kernel.pos _ _ _) (size_pos _).le

lemma mass_total (l : Fin (m+1) → I) : ∑ σ, R.mass l σ = 1 := by
  have d : R.i.succ ≠ R.j.succ := fun e => R.ne (Fin.succ_injective _ e)
  have u := R.kernel.cyclic l (Fin.succ_ne_zero R.i).symm d (Fin.succ_ne_zero R.j)
  simp only [mass,density,perm,Function.comp_apply,← Finset.sum_div,u,div_self (size_pos _).ne']

lemma mass_active {l : Fin (m+1) → I} {σ : P (m+1)} (b : R.mass l σ ≠ 0) :
    F.Active l (σ 0) := by
  by_contra h
  have y (s : Fin m) : F.edge (l (σ 0)) (l (σ s.succ)) := by
    by_contra v
    exact h ⟨_,σ.injective.ne (Fin.succ_ne_zero s),v⟩
  exact b (by simp [mass,density,perm,R.kernel.allowed _ _ _ (y R.i) (y R.j)])

def startAt (l : Fin (m+1) → I) (σ : P (m+1)) :=
  ∑ ρ ∈ Finset.univ.filter (fun ρ => rank ρ < rank σ), R.mass l ρ

lemma start_nonneg (l : Fin (m+1) → I) (σ : P (m+1)) : 0 ≤ R.startAt l σ :=
  Finset.sum_nonneg fun ρ _ => R.mass_nonneg _ ρ

lemma start_add (l : Fin (m+1) → I) (σ : P (m+1)) :
    R.startAt l σ + R.mass l σ =
      ∑ ρ ∈ Finset.univ.filter (fun ρ => rank ρ ≤ rank σ), R.mass l ρ := by
  have h : (Finset.univ.filter fun ρ => rank ρ ≤ rank σ) =
      insert σ (Finset.univ.filter fun ρ => rank ρ < rank σ) := by
    ext ρ
    have q : rank ρ = rank σ ↔ ρ = σ :=
      ⟨fun e => (Fintype.equivFin _).injective (Fin.ext e),fun e => by rw [e]⟩
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,le_iff_eq_or_lt,q]
  rw [h,Finset.sum_insert (by simp),add_comm]
  rfl

lemma start_bound (l : Fin (m+1) → I) (σ : P (m+1)) :
    R.startAt l σ + R.mass l σ ≤ 1 := by
  rw [R.start_add,← R.mass_total l]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun ρ _ _ =>
    R.mass_nonneg _ ρ

lemma start_before (l : Fin (m+1) → I) {σ ρ : P (m+1)} (h : rank σ < rank ρ) :
    R.startAt l σ + R.mass l σ ≤ R.startAt l ρ := by
  rw [R.start_add,startAt]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun π _ _ => R.mass_nonneg _ π)
  exact fun _ t => Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_of_le_of_lt
    (Finset.mem_filter.mp t).2 h⟩

end Source

end Family
end Tori
end EquivariantThinning
