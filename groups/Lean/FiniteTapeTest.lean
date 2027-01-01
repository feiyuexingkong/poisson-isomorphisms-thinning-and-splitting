module

public import SeparateTapes

@[expose] public section

/-!
# Testing one finite cloud under arbitrary distinct tape addresses
-/

open MeasureTheory MeasurableSpace Set Filter Function
open UniversalPoisson.Codes FinitePoissonSplitting IIDCloud
open PoissonGroups PoissonGroups.Binary EquivariantThinning.Cube
open scoped ENNReal

noncomputable section
namespace Homogeneous
variable {E : Type*} [MeasurableSpace E]

variable [StandardBorelSpace E] {I : Type*}

abbrev row (c : Cloud E) := enum (⟨c,rfl⟩ : Class E c.card)

lemma row_inj (c : Cloud E) : Injective (row c) := enum_inj _

lemma row_range (c : Cloud E) {z : E} : z ∈ c.pts ↔ ∃ i, row c i = z := by
  have h := mem_sample (row_inj c) (y := z)
  unfold row at h
  rwa [enum_sample] at h

lemma tape_mem (c : Cloud E) (u : ℕ → ℝ) (z : E × ℝ) :
    z ∈ (tape c u).pts ↔ ∃ i : Fin c.card, (row c i,u i.val) = z := by
  have inj : Injective (fun i : Fin c.card => (row c i,u i.val)) :=
    fun _ _ e => row_inj _ (congrArg Prod.fst e)
  have eq : tape c u = sample (fun i : Fin c.card => (row c i,u i.val)) :=
    tape_class (⟨c,rfl⟩ : Class E c.card) _
  rw [eq]
  exact mem_sample inj

lemma tape_avoid (c : Cloud E) (u : ℕ → ℝ) (B : Set (E × ℝ)) :
    tape c u ∈ avoid B ↔ ∀ i : Fin c.card, (row c i,u i.val) ∉ B := by
  constructor
  · exact fun h i => h _ ((tape_mem _ _ _).mpr ⟨i,rfl⟩)
  intro h z hz
  obtain ⟨i,rfl⟩ := (tape_mem _ _ _).mp hz
  exact h i

lemma tape_test (c : Cloud E) (k : E → I) (inj : InjOn k (c.pts : Set E))
    {B : Set (E × ℝ)} (m : MeasurableSet B) :
    seeds I {w | ∀ z ∈ c.pts, (z,w (k z)) ∉ B} =
      seeds ℕ {u | tape c u ∈ avoid B} := by
  let A := {v : Fin c.card → ℝ | ∀ i, (row c i,v i) ∉ B}
  have ma : MeasurableSet A := by
    have a (i : Fin c.card) :
        MeasurableSet {v : Fin c.card → ℝ | (row c i,v i) ∉ B} :=
      (m.preimage (measurable_const.prodMk (measurable_pi_apply i))).compl
    convert MeasurableSet.iInter a using 1
    ext v
    simp [A]
  have e : Injective (k ∘ row c) :=
    fun i j h => row_inj c (inj ((row_range _).mpr ⟨i,rfl⟩) ((row_range _).mpr ⟨j,rfl⟩) h)
  have l : {w : I → ℝ | ∀ z ∈ c.pts, (z,w (k z)) ∉ B} =
      (fun w => w ∘ (k ∘ row c)) ⁻¹' A := by
    ext w
    refine ⟨fun h i => h _ ((row_range _).mpr ⟨i,rfl⟩),?_⟩
    intro h z hz
    obtain ⟨i,rfl⟩ := (row_range _).mp hz
    exact h i
  have r : {u : ℕ → ℝ | tape c u ∈ avoid B} = (fun u => u ∘ Fin.val) ⁻¹' A :=
    Set.ext fun _ => tape_avoid _ _ _
  rw [l,r,(seeds_projection e).measure_preimage ma.nullMeasurableSet,
    (seeds_projection Fin.val_injective).measure_preimage ma.nullMeasurableSet]

end Homogeneous
