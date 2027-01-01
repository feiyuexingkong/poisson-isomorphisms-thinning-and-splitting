module

public import OrderCut

@[expose] public section

/-!
# Disjoint measurable choices with prescribed masses from one uniform variable
-/
open MeasureTheory Set Filter
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Tori
namespace Family
open Cube EquivariantThinning.Ordering IIDCloud

variable {I S : Type*} [Fintype I] [MeasurableSpace S]

variable {c : ℝ} {p : I → ℝ}

lemma interval_mass {s t : ℝ} (l : 0 ≤ s) (q : s ≤ t) (r : t ≤ 1) :
    unitLaw.real (Ioc s t) = t - s := by
  rw [unitLaw,measureReal_def,Measure.restrict_apply measurableSet_Ioc,
    inter_eq_left.mpr (show Ioc s t ⊆ Icc 0 1 from fun _ h =>
      ⟨l.trans h.1.le,h.2.trans r⟩),Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr q)]

theorem channels (hc : 0 < c) (hp : ∀ i, 0 ≤ p i) (q : ∑ i, p i ≤ c) :
    ∃ A : I → Set ℝ, UniqueCell A ∧ (∀ i, MeasurableSet (A i)) ∧
      ∀ i, c * unitLaw.real (A i) = p i := by
  let r := Fintype.equivFin I
  let l (i : I) := ∑ j ∈ Finset.univ.filter (fun j => r j < r i), p j
  have pos (i) : 0 ≤ l i := Finset.sum_nonneg (fun _ _ => hp _)
  have add (i) : l i + p i = ∑ j ∈ Finset.univ.filter (fun j => r j ≤ r i), p j := by
    have t : (Finset.univ.filter fun j => r j ≤ r i) =
        insert i (Finset.univ.filter fun j => r j < r i) := by
      ext j
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,le_iff_eq_or_lt,
        r.injective.eq_iff]
    rw [t,Finset.sum_insert (by simp),add_comm]
  have upper (i) : l i + p i ≤ c := by
    rw [add]
    exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => hp _)) q
  have before {i j} (h : r i < r j) : l i + p i ≤ l j := by
    rw [add]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => hp _)
    exact fun _ t => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      lt_of_le_of_lt (Finset.mem_filter.mp t).2 h⟩
  refine ⟨fun i => Ioc (l i / c) ((l i + p i)/c),?_,fun _ => measurableSet_Ioc,fun i => ?_⟩
  · intro x i j u v
    rcases lt_trichotomy (r i) (r j) with h|h|h
    · exact (v.1.not_ge (le_trans u.2 (div_le_div_of_nonneg_right (before h) hc.le))).elim
    · exact r.injective h
    · exact (u.1.not_ge (le_trans v.2 (div_le_div_of_nonneg_right (before h) hc.le))).elim
  · rw [interval_mass (div_nonneg (pos i) hc.le)
      (div_le_div_of_nonneg_right (le_add_of_nonneg_right (hp _)) hc.le)
      ((div_le_one hc).mpr (upper i))]
    field_simp
    ring

end Family
end Tori
end EquivariantThinning
