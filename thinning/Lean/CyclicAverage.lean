module

public import TripleKernel

@[expose] public section

/-!
# A cyclic average over permutations
-/
open MeasureTheory Set Filter
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Tori
namespace Family
open Cube EquivariantThinning.Ordering IIDCloud

variable {I S : Type*} [Fintype I] [MeasurableSpace S]
variable (F : Family I S)

variable {n : ℕ}

def rotation (a b c : Fin n) : P n :=
  Equiv.swap a b * Equiv.swap b c

lemma rotation_apply {a b c : Fin n} (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a) :
    rotation a b c a = b ∧ rotation a b c b = c ∧ rotation a b c c = a := by
  simp [rotation,Equiv.Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne ab ca.symm,
    Equiv.swap_apply_of_ne_of_ne ca bc.symm]

variable {F} {k : I → I → I → ℝ}

lemma TripleKernel.cyclic (u : F.TripleKernel k) (l : Fin n → I)
    {a b c : Fin n} (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a) :
    ∑ σ : P n, k (l (σ a)) (l (σ b)) (l (σ c)) = size n := by
  let q : P n → ℝ := fun σ => k (l (σ a)) (l (σ b)) (l (σ c))
  let v := rotation a b c
  have r := rotation_apply ab bc ca
  have step (σ : P n) : q σ + q (σ * v) + q (σ * (v * v)) = 3 := by
    simp only [q,v,Equiv.Perm.mul_apply,r.1,r.2.1,r.2.2]
    exact u.sum _ _ _
  have s (w : P n) : ∑ σ : P n, q (σ * w) = ∑ σ, q σ := Equiv.sum_comp (Equiv.mulRight w) q
  have t : (∑ σ : P n, (q σ + q (σ * v) + q (σ * (v * v)))) = size n * 3 := by
    simp only [step,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,size]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,s,s] at t
  change ∑ σ : P n, q σ = _
  linarith only [t]

end Family
end Tori
end EquivariantThinning
