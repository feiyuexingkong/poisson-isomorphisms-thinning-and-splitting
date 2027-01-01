module

public import DyadicWords

@[expose] public section

/-!
# A proper length function built from the weighted word metric
-/

open Set Function Filter TopologicalSpace
open scoped Pointwise Topology

noncomputable section
namespace Homogeneous
namespace Struble

variable {G : Type*} [Group G]

variable [TopologicalSpace G]
namespace Basis

variable (P : Basis G)


def costs (x : G) := {r : ℝ | ∃ w : List (Letter P), spell w = x ∧ cost w = r}
def len (x : G) := sInf (P.costs x)

lemma ticket {x : G} {i : ℤ} (h : x ∈ (P.disks i).carrier) :
    (2:ℝ)^i ∈ P.costs x :=
  ⟨[⟨i,x,h⟩],by simp,by simp [Letter.price]⟩

lemma exists_cost (x : G) : (P.costs x).Nonempty := by
  obtain ⟨_,h⟩ := P.exhaust x
  exact ⟨_,P.ticket h⟩

lemma costs_bdd (x : G) : BddBelow (P.costs x) := by
  refine ⟨0,?_⟩
  rintro _ ⟨w,_,rfl⟩
  exact cost_nonneg w

lemma short {x : G} {i : ℤ} (h : x ∈ (P.disks i).carrier) :
    P.len x ≤ 2 ^ i := csInf_le (P.costs_bdd x) (P.ticket h)

lemma near {x : G} {i : ℤ} (h : P.len x < 2 ^ i) :
    x ∈ (P.disks (i+1)).carrier := by
  obtain ⟨r,⟨w,e,rfl⟩,hr⟩ := exists_lt_of_csInf_lt (P.exists_cost x) h
  rw [← e]
  exact estimate w i hr.le

lemma zero : P.len 1 = 0 := by
  refine le_antisymm (csInf_le (P.costs_bdd 1) ⟨[],rfl,rfl⟩)
    (le_csInf (P.exists_cost 1) ?_)
  rintro _ ⟨w,_,rfl⟩
  exact cost_nonneg w

lemma symm (x : G) : P.len x⁻¹ = P.len x := by
  suffices ∀ x : G, P.len x⁻¹ ≤ P.len x from
    le_antisymm (this x) (by simpa only [inv_inv] using this x⁻¹)
  intro y
  apply le_csInf (P.exists_cost y)
  rintro _ ⟨w,rfl,rfl⟩
  exact csInf_le (P.costs_bdd _) (flip_word w)

lemma mul (x y : G) : P.len (x*y) ≤ P.len x + P.len y := by
  apply sub_le_iff_le_add.mp
  apply le_csInf (P.exists_cost _)
  rintro _ ⟨w,rfl,rfl⟩
  apply sub_le_comm.mp
  apply le_csInf (P.exists_cost _)
  rintro _ ⟨v,rfl,rfl⟩
  exact sub_le_iff_le_add'.mpr (csInf_le (P.costs_bdd _)
    ⟨w ++ v,append_spell _ _,append_cost _ _⟩)

def d (x y : G) := P.len (x⁻¹*y)

lemma ds (x : G) : P.d x x = 0 := by rw [d,inv_mul_cancel,P.zero]

lemma dc (x y : G) : P.d x y = P.d y x := by
  rw [d,d,← P.symm,mul_inv_rev,inv_inv]

lemma dt (x y z : G) : P.d x z ≤ P.d x y + P.d y z := by
  simpa only [d,mul_assoc,mul_inv_cancel_left] using P.mul (x⁻¹*y) (y⁻¹*z)

lemma dl (g x y : G) : P.d (g*x) (g*y) = P.d x y := by
  rw [d,d,mul_inv_rev,mul_assoc,inv_mul_cancel_left]

end Basis
end Struble
end Homogeneous
