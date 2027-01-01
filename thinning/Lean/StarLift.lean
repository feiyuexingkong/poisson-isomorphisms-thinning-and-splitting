module

public import WeakTriple
public import StarWeights

@[expose] public section

/-!
# Lifting a randomized triple rule from merged labels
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

theorem lift_kernel {J X : Type*} [Fintype J] [MeasurableSpace X]
    {D : Family J X} {k : J → J → J → ℝ} (p : D.TripleKernel k)
    (f : I → J) (s : ∀ g : J → ℝ, ∑ i, F.w i * g (f i) = ∑ j, D.w j * g j)
    (e : ∀ i j, F.edge i j → D.edge (f i) (f j)) :
    F.TripleKernel (fun i j l => k (f i) (f j) (f l)) := by
  refine ⟨fun _ _ _ => p.sym _ _ _,fun _ _ _ => p.pos _ _ _,
    fun _ _ _ => p.sum _ _ _,fun _ _ _ a b => p.allowed _ _ _ (e _ _ a) (e _ _ b),?_⟩
  intro j l
  exact (s (fun x => k x (f j) (f l))).trans (p.output _ _)

end Family
end Tori
end EquivariantThinning
