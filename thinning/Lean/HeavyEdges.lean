module

public import TouchMass

@[expose] public section

/-!
# Reversal and uniqueness of a heavy endpoint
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

def reverse (h : I → I → I) (i j : I) := if h i j = i then j else i

variable {F} {h : I → I → I} {i j : I}

lemma Endpoint.reverse_endpoint (a : F.Endpoint h) : F.Endpoint (reverse h) := by
  intro i j e
  have z := F.edge_ne e
  rcases (a i j e).1 with b|b <;> simp [reverse,← (a i j e).2,b,z,z.symm]

lemma Endpoint.reverse_cross (a : F.Endpoint h) (B : Finset I) :
    F.cross (reverse h) B = F.cross h Bᶜ := by
  rw [cross,cross,Finset.sum_comm (f := fun i j => F.crossTerm h Bᶜ i j)]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases e : F.edge i j
  · have z := F.edge_ne e
    rcases (a i j e).1 with b|b <;>
      simp [crossTerm,reverse,← (a i j e).2,b,z,z.symm,e,F.symm e,and_comm,mul_comm]
  · simp [crossTerm,e,mt F.symm e]

lemma Endpoint.reverse_cut (a : F.Endpoint h) (b : F.MatchingCut h) :
    F.MatchingCut (reverse h) := by
  intro B
  have k := b Bᶜ
  rw [F.weight_compl] at k
  rw [a.reverse_cross]
  nlinarith only [k]

lemma Matching.two_le (m : F.Matching) (a : F.FullTest) (ne : i ≠ j) :
    F.w i + F.w j ≤ 1 - F.beta := by
  by_cases e : F.edge i j
  · linarith only [a.edge_sum e,m.beta_le a]
  let B : Finset I := {i,j}
  have u := m.touch_le a Bᶜ
  have r : F.weight B = F.w i + F.w j := by simp [B,weight,ne]
  have l (x y : I) (p : F.edge x y) : x ∈ Bᶜ ∨ y ∈ Bᶜ := by
    by_contra! q
    simp only [B,Finset.mem_compl,Finset.mem_insert,Finset.mem_singleton,not_not] at q
    rcases q with ⟨rfl|rfl,rfl|rfl⟩
    · exact F.irrefl _ p
    · exact e p
    · exact e (F.symm p)
    · exact F.irrefl _ p
  rw [F.touch_eq_beta l,F.weight_compl,r] at u
  linarith only [u]

lemma Matching.light_losers (m : F.Matching) (a : F.FullTest) :
    ∃ g, F.Endpoint g ∧ F.MatchingCut g ∧
      ∀ i j, F.edge i j → g i j = i → 2 * F.w j ≤ 1 - F.beta := by
  have b {x y : I} (k : x ≠ y) := m.two_le a k
  obtain ⟨g,r,c⟩ := a
  by_cases p : ∃ i j, F.edge i j ∧ g i j = i ∧ 1 - F.beta < 2 * F.w j
  · obtain ⟨i,j,e,u,v⟩ := p
    refine ⟨_,r.reverse_endpoint,r.reverse_cut c,fun x y d z => ?_⟩
    by_cases k : y = j
    · subst y
      have t := m (F.symm d) (F.symm e)
      subst x
      simp [reverse,u,F.edge_ne e |>.symm] at z
    · linarith only [v,b k]
  · exact ⟨g,r,c,fun x y d z => le_of_not_gt fun u => p ⟨x,y,d,z,u⟩⟩

end Family
end Tori
end EquivariantThinning
