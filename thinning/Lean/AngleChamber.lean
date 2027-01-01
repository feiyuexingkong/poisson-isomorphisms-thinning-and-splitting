module

public import LabelChamber
public import PairAngles

@[expose] public section

/-!
# The angular fundamental domain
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

variable {n : ℕ}

structure Arcs : Prop where
  diag : ∀ x y, F.label x = F.label y → F.angle (x,x) = F.angle (y,y)
  tie : ∀ x y, F.label x = F.label y → F.angle (x,y) = F.angle (y,x) →
    F.angle (x,y) = 1 ∨ F.angle (x,y) = 1/2

variable {F}

lemma Arcs.pair_ne (a : F.Arcs) {i j : Fin n} (h : j ≠ i) :
    ∀ᵐ x ∂iid F.law n, F.label (x j) = F.label (x i) → F.angle (x j,x i) ≠ F.angle (x i,x j) := by
  filter_upwards [F.angle_ae h (measurable_const (a := (1:ℝ))) (by intro _ _ _; rfl),
    F.angle_ae h (measurable_const (a := (1/2:ℝ))) (by intro _ _ _; rfl)] with x p q
  exact fun b e => (a.tie _ _ b e).elim (p b) (q b)

lemma Arcs.code_ne (a : F.Arcs) {π ρ : P n} (ne : π ≠ ρ) :
    ∀ᵐ x ∂iid F.law n, pairCode (Fin n) F.sortEntry (perm π x) ≠
      pairCode (Fin n) F.sortEntry (perm ρ x) := by
  obtain ⟨i,hi⟩ : ∃ i, π i ≠ ρ i := by
    by_contra! e
    exact ne (Equiv.Perm.ext e)
  let j := π.symm (ρ i)
  have b : π j = ρ i := π.apply_symm_apply _
  have c : ρ i ≠ π i := hi.symm
  have d : ∀ᵐ x ∂iid F.law n, F.label (x (ρ i)) = F.label (x (π i)) →
      F.angle (x (ρ i),x (π i)) ≠ F.angle (x (ρ j),x (ρ i)) := by
    by_cases u : ρ j = π i
    · rw [u]
      exact a.pair_ne c
    · exact F.angle_ae c
        (F.measurable.comp ((measurable_pi_apply (ρ j)).prodMk (measurable_pi_apply (ρ i))))
        (fun _ _ k => congrArg F.angle (Prod.ext (k _ u) (k _ c)))
  filter_upwards [d] with x hx
  intro e
  have l : F.label (x (ρ i)) = F.label (x (π i)) := (F.labels_of_code e i).symm
  apply hx l
  have t : F.label (perm π x j) = F.label (perm π x i) := by
    simpa only [perm,Function.comp_apply,b] using l
  simpa only [perm,Function.comp_apply,b] using F.angle_of_code e t

lemma Arcs.domain [MeasurableEq S] (a : F.Arcs) (n : ℕ) :
    Domain F.law F.G (chamber n F.sortEntry) := by
  refine ⟨chamber_meas F.sort_meas,chamber_stable F.sort_inv,fun _ hx => hx.1,?_,?_⟩
  · intro x π ρ p q
    by_contra h
    exact (chamber_min p h).not_ge (chamber_min q (Ne.symm h)).le
  have r : ∀ᵐ x ∂iid F.law n, ∀ π ρ : P n, π ≠ ρ →
      pairCode (Fin n) F.sortEntry (perm π x) ≠ pairCode (Fin n) F.sortEntry (perm ρ x) := by
    refine ae_all_iff.mpr fun π => ae_all_iff.mpr fun ρ => ?_
    by_cases h : π = ρ
    · exact ae_of_all _ fun _ k => (k h).elim
    filter_upwards [a.code_ne h] with _ p
    exact fun _ => p
  filter_upwards [ae_injective F.law n,r] with x hx k
  obtain ⟨π,b⟩ := Finite.exists_min (fun π : P n => pairCode (Fin n) F.sortEntry (perm π x))
  refine ⟨π,hx.comp π.injective,fun ρ d => ?_⟩
  rw [perm_perm]
  exact lt_of_le_of_ne (b _) (k π _ fun e => d (mul_left_cancel (e.symm.trans (mul_one π).symm)))

end Family

namespace Coordinates

variable {I D : Type*} [Fintype I] [Fintype D]
variable [MeasurableSpace I] [MeasurableSingletonClass I]
variable (J : I → Finset D) (nonempty : ∀ i, (J i).Nonempty)
variable (w : I → ℝ) (pos : ∀ i, 0 < w i) (total : ∑ i, w i = 1)

lemma turn_tie (x : UnitAddCircle) (e : turn x = turn (-x)) :
    turn x = 1 ∨ turn x = 1/2 := by
  have h : turn x ≤ 1 := by
    have u : turn x ≤ 0 + 1 := (AddCircle.equivIoc 1 0 x).property.2
    rwa [zero_add] at u
  have l := turn_opposite x
  rw [← e] at l
  rcases h.eq_or_lt with a|a
  · exact Or.inl a
  have d : turn x + turn x - 1 ∈ Ico (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have c : ((turn x + turn x - 1 : ℝ) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_sub,AddCircle.coe_add,AddCircle.coe_period,sub_zero]
    conv_lhs => rhs; rw [e]
    rw [turn_back,turn_back,add_neg_cancel]
  exact Or.inr (by linarith only [(AddCircle.coe_eq_zero_iff_of_mem_Ico d).mp c])

theorem arcs : (family J nonempty w pos total).Arcs := by
  constructor
  · intro x y h
    change label J x = label J y at h
    change angle J nonempty (x,x) = angle J nonempty (y,y)
    simp [angle,direction,h]
  · intro x y h
    change label J x = label J y at h
    have e : ¬edge J (label J x) (label J y) := by
      rw [h,edge,Finset.inter_self]
      exact not_not.mpr (nonempty _)
    have s := reverse_angle J nonempty y x (mt (edge_symm J) e)
    change angle J nonempty (x,y) = angle J nonempty (y,x) →
      angle J nonempty (x,y) = 1 ∨ angle J nonempty (x,y) = 1/2
    rw [s]
    simp only [angle,ite_eq_right e,turn_back]
    exact turn_tie _

end Coordinates
end Tori
end EquivariantThinning
