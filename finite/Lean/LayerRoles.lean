module

public import GateMoment
public import GateEvents

@[expose] public section

/-! # The marginal discrepancy on a realized layer -/
open MeasureTheory Set Filter Function IIDCloud PoissonGroups EquivariantThinning.Cube
open UniversalPoisson.Codes
noncomputable section
namespace FinitePoissonSplitting
namespace Roles


open Trial
variable {S : Type*} [MeasurableSpace S] [MeasurableEq S] {ν : Measure S}
  [IsProbabilityMeasure ν] [NullSingletonClass ν] {n : ℕ} {U : Set (Cloud S)}

def err (d : Source ν) (U : Set (Cloud S)) (n : ℕ) (w : Window) :=
  extra w (d.observed U n)

namespace Layer
variable {D : Layer n} {d : Source ν} {F : Decision ν ∅ n (Slot n)}
    (r : D.Performs d F)
include r

lemma left_error (hu : MeasurableSet U) :
    outcome ν D.p (realized F).f U - target ν D.t (initial n) U =
      -(need D.p (D.t (tail n)) * err d U n D.A) +
      ∑ i, D.L.amount i * err d U ((initial n).size i) (D.L.window i) := by
  let v (i : Slot n) := D.L.amount i * err d U ((initial n).size i) (D.L.window i)
  have z : v (initial n).all = 0 := by
    have l : ¬Proper (tail n) := (nonproper _).mpr (Or.inr rfl)
    have e := le_antisymm ((D.L.priceHigh _).trans_eq (D.L.priceZero _ l)) (D.L.nonneg _)
    exact mul_eq_zero_of_left e _
  have u := r.law.error (initial_terminal n) sample hu D.t v z
    (fun i hi => by
      rw [d.batch_law D i _ hu, D.left_law hi (d.observe_ok hu _),d.observe_integral hu]; rfl)
  refine u.trans ?_
  apply congrArg (· + ∑ i, v i)
  have ef := d.full_law (F := F) (initial n) D.A hu
    (r.selected.mono fun _ h => h.1)
  rw [ef,← d.observe_integral hu]
  exact eq_neg_of_add_eq_zero_left (D.A.cancel D.hp D.ah (d.observe_ok hu _))

lemma right_error (hu : MeasurableSet U) :
    outcome ν D.p (realized F).g U - target ν D.t (terminal n) U =
      -(need D.p (D.t (head n)) * err d U n D.B) +
      ∑ i, D.R.amount i * err d U ((terminal n).size i) (D.R.window i) := by
  let v (i : Slot n) := D.R.amount i * err d U ((terminal n).size i) (D.R.window i)
  have z : v (terminal n).all = 0 := by
    have l : ¬Proper (head n) := (nonproper _).mpr (Or.inl rfl)
    have e := le_antisymm ((D.R.priceHigh _).trans_eq (D.R.priceZero _ l)) (D.R.nonneg _)
    exact mul_eq_zero_of_left e _
  have u := r.law.error (initial_terminal n).swap (fun _ => ∅) hu D.t v z
    (fun i hi => by
      rw [d.batch_law D i _ hu, D.right_law hi (d.observe_ok hu _),d.observe_integral hu]; rfl)
  refine u.trans ?_
  apply congrArg (· + ∑ i, v i)
  have ef := d.full_law (F := F) (terminal n) D.B hu
    (r.selected.mono fun _ h => h.2)
  rw [ef,← d.observe_integral hu]
  exact eq_neg_of_add_eq_zero_left (D.B.cancel D.hp D.bh (d.observe_ok hu _))

end Layer

end Roles
end FinitePoissonSplitting
