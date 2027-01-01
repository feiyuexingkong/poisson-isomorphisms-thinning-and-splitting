module

public import TripleKernel

@[expose] public section

/-!
# Averaging a triple rule without changing the unordered output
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

lemma pairColumn_eq (p : RandomTriple I) (y z : I) :
    F.pairColumn p y z = (F.w y * F.w z) * ∑ x, F.w x * survivorRatio p x y z := by
  rw [pairColumn,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

variable {F} {p : RandomTriple I} {k : I → I → I → ℝ}

lemma Valid.kernel (a : F.Valid p) : F.TripleKernel (averaged p) := by
  refine ⟨fun _ _ _ => by rw [averaged,averaged,add_comm],?_,?_,?_,?_⟩
  · have n (x y z) : 0 ≤ survivorRatio p x y z :=
      add_nonneg (add_nonneg (a.first _ _ _) (a.second _ _ _)) (a.third _ _ _)
    exact fun _ _ _ => div_nonneg (add_nonneg (n _ _ _) (n _ _ _)) (by norm_num)
  · intro x y z
    unfold averaged survivorRatio
    linarith only [a.total x y z,a.total y z x,a.total z x y,
      a.total x z y,a.total y x z,a.total z y x]
  · intro x y z h e
    simp [averaged,survivorRatio,a.legalFirst _ _ _ h e,a.legalSecond _ _ _ h e,
      a.legalThird _ _ _ h e,a.legalFirst _ _ _ e h,a.legalSecond _ _ _ e h,
      a.legalThird _ _ _ e h]
  · intro y z
    have h := a.unordered y z
    rw [F.pairColumn_eq,F.pairColumn_eq,mul_comm (F.w z) (F.w y),← mul_add] at h
    have v := mul_pos (F.pos y) (F.pos z)
    simp only [averaged,← mul_div_assoc,mul_add,← Finset.sum_div,Finset.sum_add_distrib]
    apply mul_left_cancel₀ v.ne'
    linarith only [h]

lemma TripleKernel.valid (a : F.TripleKernel k) : F.Valid (randomOf k) := by
  have n (x y z) := div_nonneg (a.pos x y z) (by norm_num : (0:ℝ) ≤ 3)
  refine ⟨n,fun x y z => n y z x,fun x y z => n z x y,?_,?_,?_,?_,?_⟩
  · intro x y z
    simp only [randomOf,← add_div,a.sum]
    norm_num
  · intro x y z e h
    simp [randomOf,a.allowed x y z e h]
  · intro x y z e h
    simp [randomOf,a.allowed y z x e h]
  · intro x y z e h
    simp [randomOf,a.allowed z x y e h]
  · intro y z
    have u (i j l) : survivorRatio (randomOf k) i j l = k i j l := by
      simp only [survivorRatio,randomOf]
      ring
    simp only [F.pairColumn_eq,u,a.output]
    ring

theorem triple_iff (F : Family I S) : F.TripleRule ↔ ∃ k, F.TripleKernel k := by
  constructor
  · rintro ⟨p,a⟩
    exact ⟨_,a.kernel⟩
  · rintro ⟨k,a⟩
    exact ⟨_,a.valid⟩

end Family
end Tori
end EquivariantThinning
