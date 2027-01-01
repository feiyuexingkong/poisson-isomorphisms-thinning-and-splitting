module

public import MarkedRule

@[expose] public section

/-!
# Mixing finitely many equivariant outputs on the remaining configuration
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

namespace MarkedDrop

variable {F} {z y : I → ℕ} (R : F.MarkedDrop z y)
variable {J : Type*} [Fintype J] {K : J → Routing I S} {A : J → Set ℝ}

def roll (A : J → Set ℝ) (K : J → Routing I S) : Routing I S :=
  patch (fun j => R.U ⁻¹' A j) (fun j => K j ∘ R.D) ∅

lemma roll_rule (a : UniqueCell A) (m : ∀ j, MeasurableSet (A j))
    (h : ∀ j, F.VectorRule (K j)) : F.VectorRule (R.roll A K) := by
  have t : UniqueCell (fun j => R.U ⁻¹' A j) := fun _ _ _ => a _ _ _
  refine ⟨patch_meas t (fun j => (m j).preimage R.mu) (fun j => (h j).meas.comp R.md) _,?_,?_⟩
  · intro C X u
    by_cases q : ∃ j, R.U X ∈ A j
    · obtain ⟨j,q⟩ := q
      have e : X ∈ R.U ⁻¹' A j := q
      rw [roll,patch_on t _ _ e]
      exact (h j).sub C (R.D X) fun i => Finset.Subset.trans (R.sub X i) (u i)
    rw [roll,patch_off _ _ (show ¬ ∃ j, X ∈ R.U ⁻¹' A j from q)]
    exact empty_subset _
  · intro g hg X
    let Y := fun i => (X i).move g
    have e (j) : Y ∈ R.U ⁻¹' A j ↔ X ∈ R.U ⁻¹' A j := by
      rw [mem_preimage,mem_preimage,show R.U Y = R.U X from R.stable g hg X]
    by_cases u : ∃ j, X ∈ R.U ⁻¹' A j
    · obtain ⟨j,tj⟩ := u
      change R.roll A K Y = _
      rw [roll,patch_on t _ _ tj,patch_on t _ _ ((e j).mpr tj),
        Function.comp_apply,show R.D Y = _ from R.move g hg X]
      exact (h j).equiv g hg _
    have v : ¬∃ j, Y ∈ R.U ⁻¹' A j := by simpa only [e] using u
    change R.roll A K Y = _
    rw [roll,patch_off _ _ u,patch_off _ _ v]
    exact (move_empty _).symm

variable [StandardBorelSpace S]

lemma roll_mass (a : UniqueCell A) (m : ∀ j, MeasurableSet (A j))
    (h : ∀ j, F.VectorRule (K j)) {B : Set (Cloud S)} (b : MeasurableSet B) (e : ∅ ∉ B) :
    (F.conditional z).real (R.roll A K ⁻¹' B) =
      ∑ j, unitLaw.real (A j) * (F.conditional y).real (K j ⁻¹' B) := by
  have t : UniqueCell (fun j => R.U ⁻¹' A j) := fun _ _ _ => a _ _ _
  have d : Pairwise (Function.onFun Disjoint
      (fun j => R.U ⁻¹' A j ∩ (K j ∘ R.D) ⁻¹' B)) :=
    fun _ _ ne => disjoint_left.mpr fun _ p q => ne (t _ _ _ p.1 q.1)
  have q : ((fun _ : I → Cloud S => (∅ : Cloud S)) ⁻¹' B) = ∅ := by ext; simp [e]
  rw [roll,patch_preimage t,q,inter_empty,union_empty,
    measureReal_iUnion_fintype d (fun j =>
      ((m j).preimage R.mu).inter (b.preimage ((h j).meas.comp R.md)))]
  exact Finset.sum_congr rfl fun j _ => R.law _ _ (m j) (b.preimage (h j).meas)

include R in
theorem mix {c : ℝ} {p : J → ℝ} (hc : 0 < c) (hp : ∀ j, 0 ≤ p j) (q : ∑ j, p j ≤ c)
    (h : ∀ j, F.VectorRule (K j)) :
    ∃ L, F.VectorRule L ∧ ∀ B, MeasurableSet B → ∅ ∉ B →
      c * (F.conditional z).real (L ⁻¹' B) =
        ∑ j, p j * (F.conditional y).real (K j ⁻¹' B) := by
  obtain ⟨A,r,m,s⟩ := channels hc hp q
  refine ⟨R.roll A K,R.roll_rule r m h,fun B b e => ?_⟩
  rw [R.roll_mass r m h b e,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [← mul_assoc,s]

end MarkedDrop

end Family
end Tori
end EquivariantThinning
