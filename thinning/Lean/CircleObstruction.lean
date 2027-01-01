module

public import TorusPair

@[expose] public section

/-!
# A forbidden two-point interval at the lightest label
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

def IndependentRotations := ∀ i j, i ≠ j → F.edge i j

lemma min_weight [Nontrivial I] : ∃ i, (∀ j, F.w i ≤ F.w j) ∧ 2 * F.w i ≤ 1 := by
  obtain ⟨i,_,l⟩ := Finset.exists_min_image Finset.univ F.w Finset.univ_nonempty
  have m (j) := l j (Finset.mem_univ j)
  obtain ⟨j,e⟩ := exists_ne i
  have a := F.weight_le {j,i}
  rw [weight,Finset.sum_insert (by simp [e]),Finset.sum_singleton] at a
  exact ⟨i,m,by linarith only [m j,a]⟩

variable {F}

lemma IndependentRotations.forbidden {r : I → I → ℝ} (g : F.IndependentRotations)
    (p : F.Rates r) {i} (l : ∀ j, F.w i ≤ F.w j) {t : ℝ} (a : F.w i < t) (b : t < 2 * F.w i) :
    ¬ F.Feeds r t := by
  intro d
  have h := d i
  rw [amount] at h
  have u (j) : 0 ≤ 2 * (F.w i * F.w j) * r i j :=
    mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (F.pos i).le (F.pos j).le)) (p.nonneg _ _)
  have k (j) (e : j ≠ i) : r i j = 0 := by
    rcases p.rigid i j (g i j e.symm) with v|v
    · exact v
    · have q := Finset.single_le_sum (f := fun j => 2 * (F.w i * F.w j) * r i j)
        (fun j _ => u j) (Finset.mem_univ j)
      rw [h,v,mul_one] at q
      nlinarith only [q,mul_le_mul_of_nonneg_left (l j) (F.pos i).le,
        mul_lt_mul_of_pos_right b (F.pos i)]
  rw [Finset.sum_eq_single i] at h
  · nlinarith only [h,mul_le_mul_of_nonneg_left (p.bound i i) (mul_self_nonneg (F.w i)),
      mul_lt_mul_of_pos_right a (F.pos i)]
  · intro j _ e
    rw [k _ e,mul_zero]
  · simp

theorem IndependentRotations.gap [Nontrivial I] [StandardBorelSpace S]
    (g : F.IndependentRotations) :
    ∃ b, 0 < b ∧ 2*b ≤ 1 ∧ ∀ t ∈ Ioo b (2*b), 0 < pairBest F.law F.G t := by
  obtain ⟨i,l,h⟩ := F.min_weight
  refine ⟨_,F.pos i,h,fun t p => lt_of_le_of_ne pairBest_nonneg ?_⟩
  intro q
  obtain ⟨r,v,a⟩ := rates_of_zero ((F.pos i).trans p.1).le (p.2.le.trans h) q.symm
  exact g.forbidden v l p.1 p.2 a

theorem IndependentRotations.obstruction [Nontrivial I] [StandardBorelSpace S]
    (g : F.IndependentRotations) : ¬ Universal F.law F.G := by
  obtain ⟨b,l,h,q⟩ := g.gap
  intro u
  have a : 3*b/2 ∈ Ioo b (2*b) := ⟨by linarith,by linarith⟩
  exact (q _ a).ne' (universal_pair_test u ((l.trans a.1).le) (a.2.le.trans h))

end Family
end Tori
end EquivariantThinning
