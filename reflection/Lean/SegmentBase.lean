module

public import Mathlib.Probability.Independence.InfinitePi

@[expose] public section

/-! # Complete segments between adjacent inward arrow pairs -/
open MeasureTheory Set Filter Function
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry.Segment

variable {E : Type*} [MeasurableSpace E]


abbrev Piece (E : Type*) := Σ n : ℕ, Fin (n+2) → E

def good (L R : Set E) (n : ℕ) : Set (Fin (n+2) → E) :=
  {x | x 0 ∈ L ∧ x (Fin.last (n+1)) ∈ R ∧
    ∀ i : Fin (n+1), ¬(x i.castSucc ∈ R ∧ x i.succ ∈ L)}

def law (μ : Measure E) (L R : Set E) : Measure (Piece E) :=
  Measure.sum fun n : ℕ =>
    ((Measure.pi (fun _ : Fin (n+2) => μ)).restrict (good L R n)).map
      (fun x => (⟨n,x⟩ : Piece E))

lemma good_meas {L R : Set E} (l : MeasurableSet L) (r : MeasurableSet R) (n : ℕ) :
    MeasurableSet (good L R n) := by
  have ev (i : Fin (n+2)) : Measurable (fun x : Fin (n+2) → E => x i) := measurable_pi_apply _
  have h : MeasurableSet {x : Fin (n+2) → E | ∀ i : Fin (n+1),
      ¬(x i.castSucc ∈ R ∧ x i.succ ∈ L)} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => ((ev i.castSucc r).inter (ev i.succ l)).compl
  exact (ev 0 l).inter ((ev (Fin.last (n+1)) r).inter h)

lemma mk_meas (n : ℕ) :
    Measurable (fun x : Fin (n+2) → E => (⟨n,x⟩ : Piece E)) := by
  intro s hs
  exact MeasurableSpace.measurableSet_iInf.mp hs n

end RenewalSymmetry.Segment
