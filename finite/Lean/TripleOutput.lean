module

public import PairOutput

@[expose] public section

/-! # Realization of a weighted choice of a pair from a triple -/
open MeasureTheory Set Filter Function IIDCloud PoissonGroups EquivariantThinning.Cube
open UniversalPoisson.Codes
noncomputable section
namespace FinitePoissonSplitting
namespace Pairs
open Roles Trial



variable {S : Type*} [MeasurableSpace S] {ν : Measure S} {E : Graph S}
    {r a b : ℝ} {U : Set (Cloud S)}

namespace Choice
variable (D : Choice ν E r a b)

def batch : Batch S 3 1 where
  w i := if i = 2 then wt D.W else fun _ => 0
  meas i := by
    split
    · exact D.meas
    · exact measurable_const
  nonneg i z := by
    split
    · exact D.nonneg _ _ _
    · exact le_rfl
  total x := by
    rw [Finset.sum_comm]
    simp only [ite_apply,Finset.sum_ite_eq',Finset.mem_univ,ite_true,D.orbit,mul_one]
  pos := zero_lt_one

def TripleLaw (ν : Measure S) (E : Graph S) (a b : ℝ) (T : Outputs S 3) :=
  ∀ U, MeasurableSet U →
    (∫ z, hit U (T.f z) ∂iid ν 3) = a*base ν U 2 + b*marked ν E U ∧
    (∫ z, hit U (T.g z) ∂iid ν 3) = base ν U 1

variable [StandardBorelSpace S] [NullSingletonClass ν] [IsProbabilityMeasure ν]

include D in
lemma triple_layer : ∃ T, TripleLaw ν E a b T := by
  obtain ⟨F,h⟩ := realize ν D.batch
  refine ⟨realized F,?_⟩
  intro U hu
  have w {L R : Side 3} (p : Partners L R) (f : LabelRule S 3) :
      (∫ z, hit U (F.respond L f z) ∂iid ν 3) = 1*F.cell L U 2 := by
    rw [F.response_integral L U f hu]
    have v (i : Slot 3) (hi : i ≠ 2) : F.cell L U i = 0 := by
      have e := h.skip p (by decide) hu i (fun _ => by simp [batch,hi])
      simpa only [one_mul] using e
    rw [Finset.sum_eq_single 2 (fun i _ hi => v i hi) (by simp),one_mul]
  constructor
  · change (∫ z, hit U (F.respond (initial 3) sample z) ∂iid ν 3) = _
    rw [w (initial_terminal 3) sample,h.proper_cell (initial_terminal 3) hu 2 (by decide)]
    have e (z : Tuple S 3) : z ∘ (initial 3).port 2 = ![z 0,z 1] :=
      (two_eta (z ∘ (initial 3).port 2)).symm
    simp_rw [e]
    exact D.pair_average (score_meas hu) (score_bound U)
  · change (∫ z, hit U (F.respond (terminal 3) (fun _ => ∅) z) ∂iid ν 3) = _
    rw [w (initial_terminal 3).swap (fun _ => ∅),
      h.proper_cell (initial_terminal 3).swap hu 2 (by decide)]
    have e (z : Tuple S 3) : score U (z ∘ (terminal 3).port 2) = single U (z 2) :=
      single_proj ((terminal 3).port 2) z
    simp_rw [e]
    exact (D.singleton (single_meas hu) (single_norm U)).trans (single_base ν hu)

end Choice

end Pairs
end FinitePoissonSplitting
