module

public import TargetRows

@[expose] public section

/-!
# One equivariant rule on the original point configuration and its nonempty output masses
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

open TV Counts CircleRows

def dispatch (K : (I → ℕ) → Routing I S) (X : I → Cloud S) : Cloud S :=
  K (counts X) X

theorem dispatch_rule {K : (I → ℕ) → Routing I S}
    (h : ∀ z, F.VectorRule (K z)) : F.VectorRule (dispatch K) := by
  refine ⟨?_,fun C X u => (h _).sub C X u,?_⟩
  · let A := fun z => (counts (S := S)) ⁻¹' {(z : I → ℕ)}
    have t : UniqueCell A := fun _ _ _ hx hy => Eq.trans (Eq.symm hx) hy
    have m (z) : MeasurableSet (A z) := counts_meas (measurableSet_singleton z)
    have e : dispatch K = patch A K ∅ := funext fun X =>
      (patch_on t K ∅ (show X ∈ A (counts X) from rfl)).symm
    rw [e]
    exact patch_meas t m (fun z => (h z).meas) _
  · intro g hg X
    have e : counts (fun i => (X i).move g) = counts X := funext fun _ => card_move g _
    rw [dispatch,e]
    exact (h _).equiv _ hg _

lemma vector_thinning {K : Routing I S} (h : F.VectorRule K) :
    Thinning F.G (K ∘ F.parts) := by
  refine ⟨h.meas.comp F.parts_meas,fun C => h.sub C (F.parts C) (fun _ => Finset.Subset.refl _),
    fun g hg C => ?_⟩
  rw [Function.comp_apply,show F.parts (C.move g) = fun i => (F.parts C i).move g from
    funext (F.parts_move hg C),h.equiv g hg]
  rfl

variable [StandardBorelSpace S] {a : ℝ} {B : Set (Cloud S)}

lemma dispatched_mass (w : F.EqualWeights) (ha : 0 ≤ a) (mB : MeasurableSet B)
    {K : (I → ℕ) → Routing I S} (h : ∀ z, F.VectorRule (K z)) :
    HasSum (fun z => CircleRows.weight a z * (F.conditional z).real (K z ⁻¹' B))
      ((process F.law (pois a)).real ((dispatch K ∘ F.parts) ⁻¹' B)) := by
  have b := mB.preimage (F.dispatch_rule h).meas
  have t := F.product_sum ha b
  rw [← F.independent_parts ha,measureReal_def,Measure.map_apply F.parts_meas b,weight_eq w] at t
  refine t.congr_fun fun z => ?_
  have e : dispatch K ⁻¹' B =ᵐ[F.conditional z] K z ⁻¹' B := by
    filter_upwards [F.conditional_counts z] with X hx
    simp [dispatch,hx]
  rw [measureReal_congr e]

variable {b : ℝ}

theorem output_nonempty (w : F.EqualWeights) (ha : 0 ≤ a) (hb : 0 ≤ b)
    {s : (I → ℕ) → I → ℝ} (p : ∀ i, HasSum (fun z => s z i) (pois b 1 / Fintype.card I))
    {K : (I → ℕ) → Routing I S} (h : ∀ z, F.Correct a b z (s z) (K z))
    (mB : MeasurableSet B) (no : ∅ ∉ B) :
    (process F.law (pois a)).real ((dispatch K ∘ F.parts) ⁻¹' B) =
      (process F.law (pois b)).real B := by
  have l := (F.high_sum w hb mB).add (F.low_sum w hb mB p)
  rw [F.target_total hb mB no] at l
  exact (F.dispatched_mass w ha mB (fun z => (h z).1)).unique
    (l.congr_fun fun z => (h z).2 B mB no)

end Family
end Tori
end EquivariantThinning
