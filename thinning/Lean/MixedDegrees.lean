module

public import Slots
public import CircleObstruction

@[expose] public section

/-!
# Integral singleton supply from mixed orbits
-/
open MeasureTheory Set Filter
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Tori
namespace Family
open Flow TV

variable {I S : Type*} [Fintype I] [MeasurableSpace S]
variable (F : Family I S)

open Counts Bands

def degree (r : I → I → ℝ) (i : I) : ℕ :=
  ∑ j, if j ≠ i ∧ r i j = 1 then 1 else 0

def EqualWeights := ∀ i, F.w i = 1 / Fintype.card I

variable {F} {r : I → I → ℝ}
lemma IndependentRotations.degree_sum (t : F.IndependentRotations) (h : F.Rates r) (i) :
    (degree r i : ℝ) + r i i = ∑ j, r i j := by
  have e (j) : r i j = (if j ≠ i ∧ r i j = 1 then 1 else 0) +
      (if j = i then r i i else 0) := by
    by_cases n : j = i
    · subst j; simp
    rcases h.rigid i j (t i j (Ne.symm n)) with a|a <;> simp [n,a]
  rw [Finset.sum_congr rfl (fun j _ => e j)]
  simp [degree,Finset.sum_add_distrib]

lemma IndependentRotations.total_degree (t : F.IndependentRotations) (h : F.Rates r) :
    2 * ∑ i, (degree r i : ℝ) ≤ (Fintype.card I : ℝ) * (Fintype.card I - 1 : ℝ) := by
  let a := fun i j => if j = i then 0 else r i j
  have b (i) : ∑ j, a i j = (degree r i : ℝ) := by
    have v (j) : a i j + (if j = i then r i i else 0) = r i j := by
      by_cases n : j = i <;> simp [a,n]
    have e := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => v j)
    rw [Finset.sum_add_distrib,Finset.sum_ite_eq',ite_eq_left (Finset.mem_univ _),
      ← t.degree_sum h i] at e
    exact add_right_cancel e
  have u (i j) : a i j + a j i ≤ 1 - (if j = i then 1 else 0) := by
    by_cases n : j = i
    · subst j; simp [a]
    simpa [a,n,(Ne.symm n)] using h.bound i j
  have v := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => u i j
  have c : (∑ i, ∑ j, a j i) = ∑ i, ∑ j, a i j := Finset.sum_comm
  simp only [Finset.sum_add_distrib,c,b,Finset.sum_sub_distrib,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at v
  rw [two_mul,mul_sub,mul_one]
  exact v

lemma IndependentRotations.normalized_amount (t : F.IndependentRotations) (w : F.EqualWeights)
    (h : F.Rates r) (a : ℝ) (i : I) :
    pois a 2 * F.amount r i =
      Real.exp (-a) * (a / Fintype.card I)^2 * ((degree r i : ℝ) + r i i) := by
  unfold EqualWeights at w
  simp only [amount,w,← Finset.mul_sum,← t.degree_sum h i,pois_two]
  ring

end Family
end Tori
end EquivariantThinning
