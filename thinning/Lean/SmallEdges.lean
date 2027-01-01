module

public import FullMatching

@[expose] public section

/-!
# Bounds implied by the endpoint cuts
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

def Matching := ∀ ⦃i j k⦄, F.edge i j → F.edge i k → j = k

def edgeTerm (i j : I) := if F.edge i j then F.w i * F.w j else 0

def beta := ∑ i, ∑ j, F.edgeTerm i j

def chosen (h : I → I → I) :=
  Finset.univ.filter (fun i => ∃ j, F.edge i j ∧ h i j = i)

lemma beta_nonneg : 0 ≤ F.beta :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    ite_nonneg (mul_nonneg (F.pos i).le (F.pos j).le) le_rfl

lemma cross_nonneg (h) (B) (i j : I) : 0 ≤ F.crossTerm h B i j :=
  ite_nonneg (mul_nonneg (F.pos i).le (F.pos j).le) le_rfl

variable {F} {h : I → I → I} {i j : I}

lemma cross_le (b : F.MatchingCut h) (B : Finset I) (e : F.edge i j)
    (p : h i j = i) (a : i ∈ B) (c : j ∉ B) :
    F.weight B ^ 2 + 2 * (F.w i * F.w j) ≤ F.weight B := by
  have l : F.w i * F.w j ≤ F.cross h B := calc
    _ = F.crossTerm h B i j := (ite_eq_left ⟨a,c,e,p⟩).symm
    _ ≤ ∑ k, F.crossTerm h B i k :=
      Finset.single_le_sum (f := F.crossTerm h B i) (fun k _ => F.cross_nonneg h B i k) (Finset.mem_univ j)
    _ ≤ _ := Finset.single_le_sum (f := fun k => ∑ l, F.crossTerm h B k l)
      (fun k _ => Finset.sum_nonneg fun l _ => F.cross_nonneg h B k l) (Finset.mem_univ i)
  exact le_trans (by gcongr) (b B)

lemma outside_of_chosen (b : F.MatchingCut h) (e : F.edge i j) (p : h i j = i) :
    max (F.w i) (F.w j) ≤ 1 - F.w i - F.w j := by
  have a := cross_le b {i} e p (by simp) (by simp [F.edge_ne e |>.symm])
  have c := cross_le b {j}ᶜ e p (by simp [F.edge_ne e]) (by simp)
  rw [F.weight_compl] at c
  simp only [weight,Finset.sum_singleton] at a c
  refine max_le (le_of_mul_le_mul_left ?_ (F.pos j)) (le_of_mul_le_mul_left ?_ (F.pos i))
  · nlinarith only [c]
  · nlinarith only [a]

lemma FullTest.outside (a : F.FullTest) (e : F.edge i j) :
    max (F.w i) (F.w j) ≤ 1 - F.w i - F.w j := by
  obtain ⟨g,r,b⟩ := a
  rcases (r i j e).1 with k|k
  · exact outside_of_chosen b e k
  · rw [max_comm,sub_right_comm]
    exact outside_of_chosen b (F.symm e) ((r i j e).2.symm.trans k)

lemma FullTest.lt_half (a : F.FullTest) (e : F.edge i j) : F.w i < 1/2 := by
  linarith only [(le_max_left _ _).trans (a.outside e),F.pos j]

lemma FullTest.edge_sum (a : F.FullTest) (e : F.edge i j) : F.w i + F.w j ≤ 2/3 := by
  linarith only [(le_max_left _ _).trans (a.outside e),(le_max_right _ _).trans (a.outside e)]

lemma Matching.mem_chosen (m : F.Matching) (e : F.edge i j) :
    i ∈ F.chosen h ↔ h i j = i := by
  simp only [chosen,Finset.mem_filter,Finset.mem_univ,true_and]
  refine ⟨?_,fun z => ⟨j,e,z⟩⟩
  rintro ⟨k,v,z⟩
  rwa [← m v e]

lemma cross_all (a : F.Endpoint h) {B : Finset I}
    (c : ∀ i j, F.edge i j → (i ∈ B ↔ h i j = i)) : 2 * F.cross h B = F.beta := by
  have term (i j) : F.crossTerm h B i j + F.crossTerm h B j i = F.edgeTerm i j := by
    by_cases e : F.edge i j
    · have z := F.edge_ne e
      rcases (a i j e).1 with v|v <;>
        simp [crossTerm,edgeTerm,c i j e,c j i (F.symm e),e,F.symm e,← (a i j e).2,v,z,z.symm,mul_comm]
    · simp [crossTerm,edgeTerm,e,mt F.symm e]
  have k : F.cross h B = ∑ i, ∑ j, F.crossTerm h B j i := Finset.sum_comm
  rw [two_mul,k]
  conv_lhs => lhs; rw [← k]
  simp only [cross,beta,← Finset.sum_add_distrib,term]

lemma Matching.beta_le (m : F.Matching) (a : F.FullTest) : F.beta ≤ 1/4 := by
  obtain ⟨g,r,b⟩ := a
  have d := b (F.chosen g)
  rw [cross_all r (fun _ _ e => m.mem_chosen e)] at d
  nlinarith only [d,sq_nonneg (F.weight (F.chosen g) - 1/2)]

end Family
end Tori
end EquivariantThinning
