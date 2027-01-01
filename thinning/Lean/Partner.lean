module

public import TripleKernel

@[expose] public section

/-!
# The partner and outside masses of a label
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

def neighborMass (y : I) := ∑ x, if F.edge x y then F.w x else 0

def outsideMass (y : I) := 1 - F.w y - F.neighborMass y

def ratio (y : I) := F.neighborMass y / F.outsideMass y

def own (y : I) := F.w y / F.outsideMass y

lemma neighbor_zero {i : I} (p : ¬ ∃ j, F.edge i j) : F.neighborMass i = 0 := by
  unfold neighborMass
  exact Finset.sum_eq_zero fun j _ => ite_eq_right fun e => p ⟨j,F.symm e⟩

variable {F} {i j : I}

lemma Matching.neighbor (m : F.Matching) (e : F.edge i j) : F.neighborMass i = F.w j := by
  rw [neighborMass,Finset.sum_eq_single j]
  · exact ite_eq_left (F.symm e)
  · intro k _ ne
    exact ite_eq_right fun l => ne (m (F.symm l) e)
  · simp

lemma Matching.outside_eq (m : F.Matching) (e : F.edge i j) :
    F.outsideMass i = 1 - F.w i - F.w j := by rw [outsideMass,m.neighbor e]

lemma Matching.outside_pos (m : F.Matching) (a : F.FullTest) (e : F.edge i j) :
    0 < F.outsideMass i := by
  rw [m.outside_eq e]
  exact (F.pos i).trans_le ((le_max_left _ _).trans (a.outside e))

lemma Matching.own_eq (m : F.Matching) (e : F.edge i j) :
    F.own i = F.ratio j := by
  rw [own,ratio,m.neighbor (F.symm e),m.outside_eq e,m.outside_eq (F.symm e),sub_right_comm]

lemma Matching.ratio_unit (m : F.Matching) (a : F.FullTest) (i : I) :
    F.ratio i ∈ Icc (0:ℝ) 1 := by
  by_cases p : ∃ j, F.edge i j
  · obtain ⟨j,e⟩ := p
    have b := m.outside_pos a e
    rw [ratio,m.neighbor e]
    exact ⟨div_nonneg (F.pos j).le b.le,(div_le_one b).mpr
      ((le_max_right _ _).trans (a.outside e) |>.trans_eq (m.outside_eq e).symm)⟩
  · simp [ratio,F.neighbor_zero p]

lemma Matching.ratio_mass (m : F.Matching) (a : F.FullTest) (i : I) :
    F.ratio i * F.outsideMass i = F.neighborMass i := by
  by_cases p : ∃ j, F.edge i j
  · obtain ⟨j,e⟩ := p
    exact div_mul_cancel₀ _ (m.outside_pos a e).ne'
  · simp [ratio,F.neighbor_zero p]

end Family
end Tori
end EquivariantThinning
