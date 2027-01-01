module

public import PairConstruct

@[expose] public section

/-!
# Zero obstruction and failure of conditional diffuseness

The two phenomena are separate. A rigid pair of components precludes
a diffuse statistic but need not preclude a full orientation.
-/
open Set Filter MeasureTheory IIDCloud
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Tori
namespace Family
open TV Pair

variable {I S : Type*} [Fintype I] [MeasurableSpace S]
variable (F : Family I S)

lemma all_rates : ∃ a, F.Rates a ∧ ∀ i j, a i j + a j i = 1 := by
  obtain ⟨k,hk⟩ := Countable.exists_injective_nat I
  let a := fun i j => if F.edge i j then if k i < k j then (1:ℝ) else 0 else 1/2
  have full (i j) : a i j + a j i = 1 := by
    by_cases h : F.edge i j
    · have e := hk.ne (F.edge_ne h)
      rcases lt_or_gt_of_ne e with l|l <;> simp [a,h,F.symm h,l,l.not_gt]
    · have n := mt F.symm h
      norm_num [a,h,n]
  refine ⟨a,⟨?_,fun i j => (full i j).le,?_⟩,full⟩
  · intro i j
    unfold a
    split_ifs <;> norm_num
  · intro i j e
    simp only [a,ite_eq_left e]
    split <;> simp

lemma full_total {a : I → I → ℝ} (h : ∀ i j, a i j + a j i = 1) :
    ∑ i, F.amount a i = 1 := by
  let x (i j) := F.w i * F.w j * a i j
  have k (i j) : x i j + x j i = F.w i * F.w j := by
    unfold x
    rw [mul_comm (F.w j) (F.w i),← mul_add,h,mul_one]
  have e : (∑ i, ∑ j, x i j) + (∑ i, ∑ j, x j i) = 1 := by
    rw [← Finset.sum_add_distrib]
    simp only [← Finset.sum_add_distrib,k,← Finset.mul_sum,F.total,mul_one]
  rw [Finset.sum_comm (f := fun i j => x j i),← two_mul] at e
  simpa only [amount,x,mul_assoc,← Finset.mul_sum] using e

theorem tau_zero : tau F.law F.G = 0 := by
  obtain ⟨a,h,b⟩ := F.all_rates
  have e := h.first (A := univ) MeasurableSet.univ
  simp only [show ∀ i, (F.comp i).real univ = 1 from fun _ => by simp [Measure.real],
    mul_one,F.full_total b] at e
  have k := hit_winner (ν := F.law) (B := univ) h.admissible
    (show MeasurableSet (single ⁻¹' (univ : Set (Cloud S))) by simp)
  rw [preimage_univ,univ_inter,preimage_univ,e] at k
  exact le_antisymm (by linarith only [covered_bound F.law h.admissible,k])
    (tau_unit _ _).1

lemma witness_in (i : I) {P : S → Prop} (h : ∀ᵐ x ∂F.law, P x) :
    ∃ x, F.label x = i ∧ P x := by
  by_contra! ne
  have e : F.law {x | F.label x = i} = 0 :=
    measure_mono_null (fun x hx => ne x hx) (ae_iff.mp h)
  have z := F.fibre_mass i
  rw [measureReal_def,e,ENNReal.toReal_zero] at z
  exact (F.pos _).ne z

theorem no_statistic {i j : I} (h : F.edge i j) : ¬ PairStatistic F.law F.G := by
  rintro ⟨r,_,d,_,s⟩
  obtain ⟨x,hx,dx⟩ := F.witness_in i d
  obtain ⟨y,hy⟩ := F.label_exists j
  obtain ⟨v,hv,k⟩ := F.witness_in j (dx (r (x,y)))
  obtain ⟨g,hg,a,b⟩ := F.orbit x y x v (by rw [hx,hy]; exact h) rfl (hv.trans hy.symm)
  have z := s g hg x y
  rw [a,b] at z
  exact k z

end Family
end Tori
end EquivariantThinning
