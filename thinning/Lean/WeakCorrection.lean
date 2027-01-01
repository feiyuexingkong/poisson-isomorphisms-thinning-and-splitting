module

public import TripleMatching

@[expose] public section

/-!
# The matching corrections need only the sum bound on each edge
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

def Light := ∀ i j, F.edge i j → F.w i + F.w j ≤ 2/3

variable {F} {i j : I}

lemma Matching.light_outside (m : F.Matching) (l : F.Light) (e : F.edge i j) :
    0 < F.outsideMass i := by
  rw [m.outside_eq e]
  linarith only [l i j e]

lemma Matching.light_sum (m : F.Matching) (l : F.Light) (e : F.edge i j) :
    F.ratio i + F.ratio j ≤ 2 := by
  have p := m.light_outside l e
  rw [ratio,ratio,m.neighbor e,m.neighbor (F.symm e),
    show F.outsideMass j = F.outsideMass i by
      rw [m.outside_eq e,m.outside_eq (F.symm e),sub_right_comm],
    ← add_div,div_le_iff₀ p,m.outside_eq e]
  linarith only [l _ _ e]

lemma Matching.light_pos (m : F.Matching) (l : F.Light) (i : I) : 0 ≤ F.ratio i := by
  by_cases p : ∃ j, F.edge i j
  · obtain ⟨j,e⟩ := p
    rw [ratio,m.neighbor e]
    exact (div_pos (F.pos j) (m.light_outside l e)).le
  · simp [ratio,F.neighbor_zero p]

lemma Matching.light_bound (m : F.Matching) (l : F.Light) (i : I) : F.ratio i ≤ 2 := by
  by_cases p : ∃ j, F.edge i j
  · obtain ⟨j,e⟩ := p
    linarith only [m.light_sum l e,m.light_pos l j]
  · norm_num [ratio,F.neighbor_zero p]

lemma Matching.weak_delta (m : F.Matching) (l : F.Light) (x y : I) :
    -1 ≤ F.delta x y ∧ F.delta x y ≤ F.ratio y := by
  have k := m.light_pos l y
  unfold delta
  split_ifs <;> constructor <;> linarith

lemma Matching.weak_gamma (m : F.Matching) (l : F.Light) (x y : I) :
    (if x = y then (-2:ℝ) else 0) ≤ F.gamma x y := by
  unfold gamma
  split
  · linarith only [m.light_bound l y]
  split
  · rename_i e
    rw [m.own_eq (F.symm e)]
    exact m.light_pos l _
  · exact le_rfl

lemma Matching.weak_mean (m : F.Matching) (l : F.Light) (y) :
    ∑ x, F.w x * F.delta x y = 0 := by
  have b : F.outsideMass y * F.ratio y = F.neighborMass y := by
    by_cases p : ∃ j, F.edge y j
    · obtain ⟨j,e⟩ := p
      rw [ratio,mul_div_cancel₀ _ (m.light_outside l e).ne']
    · simp [ratio,F.neighbor_zero p]
  simp only [F.delta_term,Finset.sum_sub_distrib,← Finset.sum_mul,F.total,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  exact sub_eq_zero.mpr b

end Family
end Tori
end EquivariantThinning
