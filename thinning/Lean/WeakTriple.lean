module

public import WeakCorrection

@[expose] public section

/-!
# Eligible deletion when each edge has mass at most two thirds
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

variable {F}

lemma Matching.weak_pos (m : F.Matching) (l : F.Light) (x y z) :
    0 ≤ F.cycle x y z := by
  unfold cycle
  split
  · linarith only [(m.weak_delta l x y).1]
  · rename_i n
    split
    · rename_i e
      linarith only [(m.weak_delta l x y).2,(m.weak_delta l x z).2,m.light_sum l e]
    · have p := m.weak_gamma l x y
      have q := m.weak_gamma l x z
      by_cases u : x = y
      · subst x
        rw [ite_eq_left rfl] at p
        rw [ite_eq_right n] at q
        linarith only [p,q]
      · rw [ite_eq_right u] at p
        split at q <;> linarith only [p,q]

lemma Matching.weak_output (m : F.Matching) (l : F.Light) (y z) :
    ∑ x, F.w x * F.cycle x y z = 1 := by
  by_cases r : y = z
  · simp only [cycle,ite_eq_left r,mul_add,mul_one,Finset.sum_add_distrib,F.total,m.weak_mean l,add_zero]
  by_cases e : F.edge y z
  · simp only [cycle,ite_eq_right r,ite_eq_left e,mul_sub,mul_one,← mul_div_assoc,
      mul_add,Finset.sum_sub_distrib,← Finset.sum_div,Finset.sum_add_distrib,F.total,m.weak_mean l]
    norm_num
  · simp only [cycle,ite_eq_right r,ite_eq_right e,mul_add,mul_one,← mul_div_assoc,
      Finset.sum_add_distrib,← Finset.sum_div,F.total,F.gamma_mean]
    norm_num

theorem Matching.light_kernel (m : F.Matching) (l : F.Light) : F.TripleKernel F.cycle :=
  ⟨F.cycle_sym,m.weak_pos l,m.cycle_sum,m.cycle_allowed,m.weak_output l⟩

end Family
end Tori
end EquivariantThinning
