module

public import Inspect
public import Mathlib.Logic.Equiv.Fintype

@[expose] public section

/-! # The total mass of the inspected candidates over all labellings -/
open MeasureTheory Set Filter Function IIDCloud PoissonGroups EquivariantThinning.Cube
open UniversalPoisson.Codes
noncomputable section
namespace FinitePoissonSplitting
namespace Roles


variable {m n : ℕ} {z : Tuple Seed n}

theorem equal_orbits (hz : Injective (tags z)) (e f : Port (m+1) n)
    (a b : Fin (m+1)) {W : Fin (m+1) → Tuple Seed (m+1) → ℝ}
    (law : ∀ x, Injective (tags x) → ∀ π : Perm (m+1), W a (x ∘ π) = W (π a) x) :
    (∑ π : Perm n, W a (perm π z ∘ e)) = ∑ π : Perm n, W b (perm π z ∘ f) := by
  let τ := Equiv.swap a b
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair e (f ∘ τ) e.injective
    (f.injective.comp τ.injective)
  refine (Equiv.sum_comp (Equiv.mulRight σ)
    (fun π : Perm n => W a (perm π z ∘ e))).symm.trans ?_
  refine Finset.sum_congr rfl fun π _ => ?_
  have h : perm (Equiv.mulRight σ π) z ∘ e = (perm π z ∘ f) ∘ τ :=
    funext fun i => congrArg (fun j => z (π j)) (hσ i)
  have good : Injective (tags (perm π z ∘ f)) := hz.comp (π.injective.comp f.injective)
  rw [h,law _ good,show τ a = b from Equiv.swap_apply_left _ _]

namespace Window
variable (w : Window)

theorem fail_orbits (hz : Injective (tags z)) (e f : Port (m+1) n)
    (a b : Fin (m+1)) (k : ℕ) :
    (∑ π : Perm n, w.fail a k (perm π z ∘ e)) =
      ∑ π : Perm n, w.fail b k (perm π z ∘ f) :=
  equal_orbits hz e f a b (W := fun a => w.fail a k)
    (fun x hx π => w.run_perm a 1 k x hx π)

theorem orbit_total (hz : Injective (tags z)) (e f : Port (m+1) n)
    (a b : Fin (m+1)) (k : ℕ) :
    (∑ π : Perm n, w.gain a k (perm π z ∘ e)) +
      (∑ π : Perm n, w.fail b k (perm π z ∘ f)) = num n := by
  let L := (∑ π : Perm n, w.gain a k (perm π z ∘ e)) +
      (∑ π : Perm n, w.fail b k (perm π z ∘ f))
  have each (i : Fin (m+1)) : L =
      (∑ π : Perm n, w.gain i k (perm π z ∘ e)) +
      (∑ π : Perm n, w.fail i k (perm π z ∘ e)) :=
    congrArg₂ (· + ·) (equal_orbits hz e e a i (W := fun a => w.gain a k)
      (fun x hx π => w.gain_perm a k x hx π)) (w.fail_orbits hz f e b i k)
  have h : (∑ _ : Fin (m+1), L) = ∑ _ : Perm n, ((m:ℝ)+1) := by
    simp_rw [← Finset.sum_add_distrib] at each
    rw [Finset.sum_congr rfl (fun i _ => each i),Finset.sum_comm]
    exact Finset.sum_congr rfl fun π _ => by
      rw [Finset.sum_add_distrib]
      exact w.total k _
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,
    Nat.cast_one] at h
  exact mul_left_cancel₀ (by positivity : (m:ℝ)+1 ≠ 0) (h.trans (mul_comm _ _))

end Window

end Roles
end FinitePoissonSplitting
