module

public import SmallEdges

@[expose] public section

/-!
# Mass of edges meeting a set of labels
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

def touchTerm (B : Finset I) (i j : I) :=
  if F.edge i j ∧ (i ∈ B ∨ j ∈ B) then F.w i * F.w j else 0

def touch (B : Finset I) := ∑ i, ∑ j, F.touchTerm B i j

def chargeTerm (R : I → I → Prop) (B : Finset I) (i j : I) :=
  if i ∈ B ∧ F.edge i j ∧ R i j then F.w i * F.w j else 0

def charge (R : I → I → Prop) (B : Finset I) := 2 * ∑ i, ∑ j, F.chargeTerm R B i j

lemma touch_le_beta (B : Finset I) : F.touch B ≤ F.beta := by
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  by_cases e : F.edge i j
  · simp only [touchTerm,edgeTerm,e,true_and,ite_true]
    split
    · exact le_rfl
    · exact mul_nonneg (F.pos i).le (F.pos j).le
  · simp [touchTerm,edgeTerm,e]

lemma touch_eq_beta {B : Finset I} (c : ∀ i j, F.edge i j → i ∈ B ∨ j ∈ B) : F.touch B = F.beta := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases e : F.edge i j
  · simp [touchTerm,edgeTerm,e,c i j e]
  · simp [touchTerm,edgeTerm,e]

lemma charge_expand (R : I → I → Prop) (B : Finset I) :
    F.charge R B = ∑ i, ∑ j, (F.chargeTerm R B i j + F.chargeTerm R B j i) := by
  simp only [charge,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => F.chargeTerm R B j i),two_mul]

lemma touch_le_charge (B : Finset I) : F.touch B ≤ F.charge (fun _ _ => True) B := by
  rw [F.charge_expand]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have k := mul_nonneg (F.pos i).le (F.pos j).le
  by_cases e : F.edge i j
  · by_cases l : i ∈ B <;> by_cases r : j ∈ B <;>
      simp [touchTerm,chargeTerm,e,F.symm e,l,r,mul_comm (F.w j) (F.w i),k]
  · simp [touchTerm,chargeTerm,e,mt F.symm e]

variable {F} {R : I → I → Prop} {t : ℝ}

lemma Matching.charge_le (m : F.Matching) (a : ∀ i j, F.edge i j → R i j → 2 * F.w j ≤ t)
    (ht : 0 ≤ t) (B : Finset I) : F.charge R B ≤ t * F.weight B := by
  rw [charge,← F.membership B,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases p : ∃ j, F.edge i j ∧ R i j
  · obtain ⟨j,e,r⟩ := p
    rw [Finset.sum_eq_single j]
    · by_cases b : i ∈ B
      · simp only [chargeTerm,b,e,r,and_self,ite_true]
        nlinarith only [mul_le_mul_of_nonneg_right (a i j e r) (F.pos i).le]
      · simp [chargeTerm,b]
    · intro k _ ne
      have u : ¬ F.edge i k := fun d => ne (m d e)
      simp [chargeTerm,u]
    · simp
  · have d (j) : F.chargeTerm R B i j = 0 := ite_eq_right fun x => p ⟨j,x.2⟩
    simp only [d,Finset.sum_const_zero,mul_zero]
    exact mul_nonneg ht (ite_nonneg (F.pos _).le le_rfl)

lemma Matching.touch_le (m : F.Matching) (a : F.FullTest) (B : Finset I) : F.touch B ≤ F.weight B := by
  exact (F.touch_le_charge B).trans ((m.charge_le (t := 1)
    (fun i j e _ => by linarith only [a.lt_half (F.symm e)]) zero_le_one B).trans_eq (one_mul _))

end Family
end Tori
end EquivariantThinning
