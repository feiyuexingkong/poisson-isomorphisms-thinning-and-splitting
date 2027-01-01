module

public import SeparateTapes
public import IndependentFields

@[expose] public section

/-!
# Separating the zeroth row of an iid array
-/

open MeasureTheory MeasurableSpace Set Filter Function
open UniversalPoisson.Codes FinitePoissonSplitting IIDCloud
open PoissonGroups PoissonGroups.Binary EquivariantThinning.Cube
open scoped ENNReal

noncomputable section
namespace Homogeneous
variable {E : Type*} [MeasurableSpace E]


def splitRows (x : ℕ → ℕ → ℝ) := (x 0, fun i : ℕ => x (i+1))

lemma row_split : MeasurePreserving splitRows streams ((seeds ℕ).prod streams) := by
  classical
  let f := fun x : ℕ → ℕ → ℝ => fun i : ℕ => x (i+1)
  let d := fun x : ℕ → ℕ → ℝ => x 0
  have md : MeasurePreserving d streams (seeds ℕ) :=
    ⟨measurable_pi_apply 0,Measure.infinitePi_map_eval _ _⟩
  have mf : Measurable f := Measurable.of_eval fun i => measurable_pi_apply (i+1)
  change MeasurePreserving (fun x => (d x,f x)) streams ((seeds ℕ).prod streams)
  suffices t : MeasurePreserving (fun x => (d x,f x)) streams ((streams.map d).prod streams) by
    rwa [md.map_eq] at t
  refine cylinder_product md.measurable mf ?_
  intro C mC s B mB
  let A : ℕ → Set (ℕ → ℝ) := fun i => Nat.casesOn i C B
  have h0 : A 0 = C := rfl
  have hs (i : ℕ) : A (i+1) = B i := rfl
  have n : 0 ∉ s.image Nat.succ := by simp
  have m (i : ℕ) (hi : i ∈ insert 0 (s.image Nat.succ)) : MeasurableSet (A i) := by
    cases i with
    | zero => exact mC
    | succ i => exact mB _ (by simpa using hi)
  have eq : d ⁻¹' C ∩ f ⁻¹' Set.pi (s : Set ℕ) B =
      Set.pi (↑(insert 0 (s.image Nat.succ)) : Set ℕ) A := by
    ext x
    simp only [d,f,mem_inter_iff,mem_preimage,Set.mem_pi,Finset.mem_coe,Finset.mem_insert,
      Finset.mem_image,forall_eq_or_imp,forall_exists_index,and_imp,forall_apply_eq_imp_iff₂,
      h0,hs]
  rw [eq,Measure.infinitePi_pi _ m,Finset.prod_insert n,
    Finset.prod_image (Nat.succ_injective.injOn),md.measure_preimage mC.nullMeasurableSet]
  rfl

def seriesFrom (u : ℕ × ℕ → ℝ) :=
  splitRows (fun i k => u (i,k))

theorem seriesFrom_mp : MeasurePreserving seriesFrom (seeds (ℕ × ℕ)) ((seeds ℕ).prod streams) := by
  have m : MeasurePreserving (MeasurableEquiv.curry ℕ ℕ ℝ).symm streams (seeds (ℕ × ℕ)) :=
    flatten ℕ ℕ
  exact row_split.comp (MeasurePreserving.symm _ m)

end Homogeneous
