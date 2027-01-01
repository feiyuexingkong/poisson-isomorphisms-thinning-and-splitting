module

public import StarWeights

@[expose] public section

/-!
# Supply cuts when no rigid edge is used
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

namespace Star

variable {F} (T : F.Star)

def touched (B : Finset I) := T.leaves.filter fun j => T.hub ∈ B ∨ j ∈ B

lemma touchStar (B) : F.touch B = 2*T.a*F.weight (T.touched B) := by
  let f (i j) := if i = T.hub ∧ j ∈ T.touched B then F.w i * F.w j else 0
  have u (i j) : F.touchTerm B i j = f i j + f j i := by
    by_cases p : i = T.hub
    · subst i
      by_cases d : j = T.hub
      · subst j
        simp [touchTerm,f,touched,F.irrefl]
      · simp [touchTerm,f,touched,d]
    · by_cases d : j = T.hub
      · subst j
        simp [touchTerm,f,touched,p,F.edge_iff i T.hub,or_comm,mul_comm]
      · have v : ¬ F.edge i j := fun e => (T.cover i j e).elim p d
        simp [touchTerm,f,v,p,d]
  have q : ∑ i, ∑ j, f i j = T.a * F.weight (T.touched B) := by
    rw [Finset.sum_eq_single T.hub,← F.membership,Finset.mul_sum]
    · simp [f,mul_ite,a]
    · intro i _ p
      simp [f,p]
    · simp
  simp only [touch,u,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => f j i),q]
  ring

lemma touch_hub {B : Finset I} (p : T.hub ∉ B) : F.touch Bᶜ = 2*T.a*T.b := by
  have e : T.touched Bᶜ = T.leaves := by ext; simp [touched,p]
  rw [T.touchStar,e]
  rfl

lemma touch_other {B : Finset I} (p : T.hub ∈ B) :
    F.touch Bᶜ = 2*T.a*F.weight (T.leaves \ B) := by
  have e : T.touched Bᶜ = T.leaves \ B := by ext; simp [touched,p]
  rw [T.touchStar,e]

lemma diff_left (B : Finset I) : F.weight (T.leaves \ B) ≤ T.b :=
  F.weight_mono Finset.sdiff_subset

lemma diff_out (B : Finset I) : F.weight (T.leaves \ B) ≤ 1 - F.weight B := by
  rw [← F.weight_compl]
  exact F.weight_mono fun _ p => Finset.mem_compl.mpr (Finset.mem_sdiff.mp p).2

end Star

end Family
end Tori
end EquivariantThinning
