module

public import FullNetwork

@[expose] public section

/-!
# The full pair cut test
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

def crossTerm (h : I → I → I) (B : Finset I) (i j : I) :=
  if i ∈ B ∧ j ∉ B ∧ F.edge i j ∧ h i j = i then F.w i * F.w j else 0

def cross (h : I → I → I) (B : Finset I) := ∑ i, ∑ j, F.crossTerm h B i j

def MatchingCut (h : I → I → I) :=
  ∀ B : Finset I, F.weight B ^ 2 + 2 * F.cross h B ≤ F.weight B

def FullTest := ∃ h, F.Endpoint h ∧ F.MatchingCut h

lemma membership (B : Finset I) : ∑ i, (if i ∈ B then F.w i else 0) = F.weight B := by
  rw [Finset.sum_ite_mem,Finset.univ_inter,weight]

lemma weight_nonneg (B : Finset I) : 0 ≤ F.weight B :=
  Finset.sum_nonneg fun i _ => (F.pos i).le

lemma weight_compl (B : Finset I) : F.weight Bᶜ = 1 - F.weight B := by
  rw [eq_sub_iff_add_eq,add_comm,weight,weight,Finset.sum_add_sum_compl,F.total]

lemma weight_le (B : Finset I) : F.weight B ≤ 1 := by
  exact sub_nonneg.mp ((F.weight_compl B) ▸ F.weight_nonneg Bᶜ)

lemma weight_square (B : Finset I) :
    ∑ i, ∑ j, (if i ∈ B then F.w i else 0) * (if j ∈ B then F.w j else 0) = F.weight B ^ 2 := by
  simp only [← Finset.mul_sum, ← Finset.sum_mul,F.membership,sq]

variable {F} {h : I → I → I}

lemma Endpoint.trapped_term (a : F.Endpoint h) (B : Finset I) (i j : I) :
    (if F.inside h B (i,j) then Label.squareWeights F.w (i,j) else 0) =
      (if i ∈ B then F.w i else 0) * (if j ∈ B then F.w j else 0) +
        F.crossTerm h B i j + F.crossTerm h B j i := by
  by_cases e : F.edge i j
  · have z := F.edge_ne e
    rcases (a i j e).1 with b|b <;> by_cases l : i ∈ B <;> by_cases r : j ∈ B <;>
      simp [inside,Label.squareWeights,crossTerm,e,F.symm e,← (a i j e).2,b,z,z.symm,l,r,mul_comm]
  · have k := mt F.symm e
    by_cases l : i ∈ B <;> by_cases r : j ∈ B <;>
      simp [inside,Label.squareWeights,crossTerm,e,k,l,r]

lemma Endpoint.trapped_eq (a : F.Endpoint h) (B : Finset I) :
    F.trapped h B = F.weight B ^ 2 + 2 * F.cross h B := by
  rw [trapped,Fintype.sum_prod_type]
  simp only [a.trapped_term,Finset.sum_add_distrib,F.weight_square]
  rw [Finset.sum_comm (f := fun i j => F.crossTerm h B j i),cross,two_mul,add_assoc]

variable (F) [StandardBorelSpace S]

theorem full_formula :
    IsLeast {p | ∃ h, F.Endpoint h ∧
      worst (fun B => F.weight B ^ 2 + 2 * F.cross h B - F.weight B) = p}
      (pairBest F.law F.G 1) := by
  have e (g) (p : F.Endpoint g) :
      F.fullPrice g = worst (fun B => F.weight B ^ 2 + 2 * F.cross g B - F.weight B) := by
    simp only [fullPrice,p.trapped_eq]
  obtain ⟨⟨g,p,b⟩,l⟩ := F.full_minimum
  refine ⟨⟨_,p,(e g p).symm.trans b⟩,?_⟩
  rintro _ ⟨f,t,rfl⟩
  exact l ⟨_,t,e f t⟩

theorem full_test_iff : ExactPair F.law F.G 1 ↔ F.FullTest := by
  rw [F.exact_iff_zero zero_le_one le_rfl]
  constructor
  · intro e
    obtain ⟨g,a,z⟩ := F.full_formula.1
    rw [e] at z
    refine ⟨_,a,fun B => sub_nonpos.mp ?_⟩
    exact (le_worst _ B).trans_eq z
  · rintro ⟨g,a,z⟩
    exact le_antisymm ((F.full_formula.2 ⟨_,a,rfl⟩).trans
      (worst_le fun B => sub_nonpos.mpr (z B))) pairBest_nonneg

end Family
end Tori
end EquivariantThinning
