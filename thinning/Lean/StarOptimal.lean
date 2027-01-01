module

public import StarPrice

@[expose] public section

/-!
# Optimization over subset sums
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

namespace Star

variable {F} (T : F.Star)

lemma price_symm (s : ℝ) : T.priceAt (T.b - s) = T.priceAt s := by
  rw [priceAt,priceAt,sub_sub_cancel,max_comm]

lemma price_zero {s : ℝ} (b : 0 < T.b) (lo : 0 ≤ s) (hi : s ≤ T.b) :
    T.priceAt s ≤ 0 ↔ s ≤ T.L ∧ T.b - s ≤ T.L := by
  have a := T.a_pos
  have f (z : ℝ) (h : T.M z ≤ 0) : z ≤ (1-T.a)/2 := by
    apply le_of_mul_le_mul_left _ a
    linarith only [(T.m_first z).trans h]
  have q (z : ℝ) (h : T.M z ≤ 0) (p : 0 < z) : z ≤ 1-2*T.a := by
    have e := (T.m_second z).trans h
    by_contra! d
    exact e.not_gt (mul_pos p (by linarith only [d]))
  have k (z : ℝ) (u : 0 ≤ z) (v : z ≤ T.L) : T.M z ≤ 0 := by
    obtain ⟨x,y⟩ := le_min_iff.mp v
    refine max_le le_rfl (max_le ?_ (mul_nonpos_of_nonneg_of_nonpos u (by linarith only [y])))
    nlinarith only [mul_le_mul_of_nonneg_left x a.le]
  rw [priceAt,max_le_iff]
  constructor
  · rintro ⟨x,y⟩
    have u : 0 ≤ 1-2*T.a := by
      rcases lt_or_ge 0 s with d|d
      · exact lo.trans (q _ x d)
      · have t : 0 < T.b - s := by linarith only [b,d]
        exact t.le.trans (q _ y t)
    refine ⟨le_min (f _ x) ?_,le_min (f _ y) ?_⟩
    · exact (le_or_gt s 0).elim (fun d => d.trans u) (q _ x)
    · exact (le_or_gt (T.b-s) 0).elim (fun d => d.trans u) (q _ y)
  · exact fun p => ⟨k _ lo p.1,k _ (sub_nonneg.mpr hi) p.2⟩

lemma orientation_iff {h : I → I → I} (p : F.Endpoint h) (b : 0 < T.b) :
    F.MatchingCut h ↔ F.weight (T.toHub h) ≤ T.L ∧ T.b - F.weight (T.toHub h) ≤ T.L := by
  rw [← T.price_zero b (F.weight_nonneg _) (F.weight_mono (T.toHub_sub h)),← T.price_eq p]
  constructor
  · exact fun u => worst_le fun B => sub_nonpos.mpr (u B)
  · exact fun u B => sub_nonpos.mp ((le_worst (excess F h) B).trans u)

theorem optimum [StandardBorelSpace S] :
    IsLeast {v | ∃ B : Finset I, B ⊆ T.leaves ∧ T.priceAt (F.weight B) = v}
      (pairBest F.law F.G 1) := by
  obtain ⟨⟨h,p,r⟩,k⟩ := F.full_formula
  refine ⟨⟨_,T.toHub_sub h,(T.price_eq p).symm.trans r⟩,?_⟩
  rintro _ ⟨B,e,rfl⟩
  refine k ⟨_,T.endpoint B,?_⟩
  exact (T.price_eq (T.endpoint B)).trans (by rw [T.toHub_orient e])

end Star

end Family
end Tori
end EquivariantThinning
