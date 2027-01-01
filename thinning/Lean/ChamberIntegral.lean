module

public import ChamberWeights

@[expose] public section

/-!
# Decomposing configuration events by the angular fundamental domain
-/
open MeasureTheory Set Filter IIDCloud
open scoped Classical
noncomputable section
namespace EquivariantThinning.Tori.Late
open Cube EquivariantThinning.Ordering Repair

variable {I S : Type*} [Fintype I] [MeasurableSpace S] {n : ℕ}
variable (F : Family I S)

variable {F} [StandardBorelSpace S] (a : F.Arcs)

include a in
lemma domain_integral {B : Set (Fin n → S)} (m : MeasurableSet B) :
    (iid F.law n).real B = ∑ π : P n,
      (iid F.law n).real (chamber n F.sortEntry ∩ perm π ⁻¹' B) := by
  let W (π : P n) := perm π.symm ⁻¹' chamber n F.sortEntry ∩ B
  have t := a.domain n
  have e : B =ᵐ[iid F.law n] ⋃ π, W π := by
    filter_upwards [t.full] with x hx
    obtain ⟨π,u⟩ := hx
    exact ⟨fun h => mem_iUnion.mpr ⟨π.symm,u,h⟩,fun h => (mem_iUnion.mp h).choose_spec.2⟩
  have d : UniqueCell W := by
    intro x π ρ h k
    exact Equiv.symm_bijective.injective (t.unique x _ _ h.1 k.1)
  rw [measureReal_congr e,measureReal_iUnion_fintype d.disjoint
    (fun π => (t.meas.preimage (meas_perm π.symm)).inter m)]
  apply Finset.sum_congr rfl
  intro π _
  have p := (t.meas.preimage (meas_perm π.symm)).inter m
  rw [← (mp_perm F.law π).measureReal_preimage (show MeasurableSet (W π) from p).nullMeasurableSet]
  apply congrArg
  ext x
  simp [W,perm_perm,show π * π.symm = (1 : P n) from mul_inv_cancel π]

omit [StandardBorelSpace S] in
lemma pattern_meas (F : Family I S) (A : Set (Fin n → I)) :
    MeasurableSet (F.labels ⁻¹' A) := by
  have e : F.labels ⁻¹' A = ⋃ l : A, F.row l.val := by
    ext x
    simp only [mem_preimage,mem_iUnion,Family.row,mem_ofPred_eq]
    exact ⟨fun h => ⟨⟨_,h⟩,rfl⟩,by rintro ⟨l,e⟩; rw [e]; exact l.property⟩
  rw [e]
  exact MeasurableSet.iUnion fun _ => F.row_meas _

def Symmetric (A : Set (Fin n → I)) := ∀ (π : P n) l, perm π l ∈ A ↔ l ∈ A

include a in
lemma domain_constant {B : Set (Fin n → S)} (m : MeasurableSet B)
    (s : ∀ (π : P n) x, perm π x ∈ B ↔ x ∈ B) :
    (iid F.law n).real B = Ordering.size n * (iid F.law n).real (chamber n F.sortEntry ∩ B) := by
  have p (π : P n) : perm π ⁻¹' B = B := Set.ext fun x => s π x
  rw [domain_integral a m]
  simp only [p,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Ordering.size]

omit [StandardBorelSpace S] in
lemma cover_rows [MeasurableEq S] {B : Set (Fin n → S)} (m : MeasurableSet B)
    (A : Set (Fin n → I)) :
    (iid F.law n).real (chamber n F.sortEntry ∩ (F.labels ⁻¹' A ∩ B)) =
      ∑ l : Fin n → I, if l ∈ A then (iid F.law n).real (F.cell l ∩ B) else 0 := by
  let W (l : Fin n → I) := if l ∈ A then F.cell l ∩ B else ∅
  have e : chamber n F.sortEntry ∩ (F.labels ⁻¹' A ∩ B) = ⋃ l, W l := by
    ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨h,u,b⟩
      exact ⟨F.labels x,by rw [show W (F.labels x) = _ from ite_eq_left u]; exact ⟨⟨rfl,h⟩,b⟩⟩
    · rintro ⟨l,t⟩
      unfold W at t
      split at t
      · rename_i p
        exact ⟨t.1.2,show F.labels x ∈ A by rw [show F.labels x = l from t.1.1]; exact p,t.2⟩
      · contradiction
  have d : UniqueCell W := by
    intro x i j a b
    unfold W at a b
    split at a <;> split at b <;> try contradiction
    exact Eq.trans (Eq.symm a.1.1) b.1.1
  have r (l) : MeasurableSet (W l) := by
    unfold W
    split
    · exact (F.cell_meas _).inter m
    · exact MeasurableSet.empty
  rw [e,measureReal_iUnion_fintype d.disjoint r]
  exact Finset.sum_congr rfl fun i _ => by by_cases h : i ∈ A <;> simp [W,h]

end EquivariantThinning.Tori.Late
