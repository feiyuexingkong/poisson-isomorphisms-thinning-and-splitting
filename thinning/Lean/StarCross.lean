module

public import StarGraph

@[expose] public section

/-!
# The two crossing terms of a star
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

variable {B : Finset I} {h : I → I → I}

lemma cross_at (p : T.hub ∈ B) (h) :
    F.cross h B = T.a * F.weight (T.toHub h \ B) := by
  rw [cross,Finset.sum_eq_single T.hub]
  · rw [← F.membership,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [crossTerm,p,true_and,toHub,Finset.mem_sdiff,Finset.mem_filter,T.mem_leaves,a,
      mul_ite,mul_zero]
    congr 1
    exact propext (by tauto)
  · intro i _ e
    refine Finset.sum_eq_zero fun j _ => ite_eq_right fun u => ?_
    exact u.2.1 (((T.cover _ _ u.2.2.1).resolve_left e).symm ▸ p)
  · simp

lemma cross_compl (p : T.hub ∉ B) (e : F.Endpoint h) :
    F.cross h B = T.a * F.weight (T.toHub (reverse h) \ Bᶜ) := by
  rw [← T.cross_at (Finset.mem_compl.mpr p),e.reverse_cross,compl_compl]

def excess (F : Family I S) (h : I → I → I) (B : Finset I) := F.weight B ^ 2 + 2 * F.cross h B - F.weight B

lemma excess_reverse (F : Family I S) {h : I → I → I} (e : F.Endpoint h) (B : Finset I) :
    excess (F := F) (reverse h) B = excess (F := F) h Bᶜ := by
  rw [excess,excess,e.reverse_cross,F.weight_compl]
  ring

lemma at_hub (h) :
    excess (F := F) h {T.hub} =
      2 * T.a * F.weight (T.toHub h) - T.a * (1 - T.a) := by
  have k : T.toHub h \ {T.hub} = T.toHub h := by
    ext i
    by_cases e : i = T.hub
    · subst i
      simp [T.hub_out]
    · simp [e]
  rw [excess,T.cross_at (by simp),k,F.weight_singleton,a]
  ring

lemma at_opposite (h) :
    excess (F := F) h (T.toHub h)ᶜ =
      F.weight (T.toHub h) * (2*T.a + F.weight (T.toHub h) - 1) := by
  have k : T.toHub h \ (T.toHub h)ᶜ = T.toHub h := by ext; simp
  rw [excess,T.cross_at (Finset.mem_compl.mpr (T.hub_out h)),k,F.weight_compl]
  ring

end Star

end Family
end Tori
end EquivariantThinning
