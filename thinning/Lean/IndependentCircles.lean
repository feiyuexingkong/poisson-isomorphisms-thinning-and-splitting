module

public import CircleObstruction

@[expose] public section

/-!
# Independent rotations on a finite union of circles
-/
open MeasureTheory Set Filter IIDCloud
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Tori.Circles
open TV Counts

variable {I : Type*} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]

def J (i : I) : Finset I := {i}

omit [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I] in
lemma nonempty (i : I) : (J i).Nonempty := Finset.singleton_nonempty _

variable (w : I → ℝ) (p : ∀ i, 0 < w i) (s : ∑ i, w i = 1)

def model := Coordinates.family J nonempty w p s

lemma independent : (model w p s).IndependentRotations := by
  intro i j e
  change Coordinates.edge J i j
  rw [Coordinates.edge_iff_disjoint]
  simpa [J] using e

/-- Proposition 9.1, with the geometric pair conclusions. -/
theorem weights [Nontrivial I] :
    let F := model w p s
    tau F.law F.G = 0 ∧ ¬PairStatistic F.law F.G ∧
    ∃ x y : ℝ, 0 < y ∧ y < x ∧ Feasible F.law ∅ (pois x) (pois y) ∧
      ¬ Feasible F.law F.G (pois x) (pois y) := by
  intro F
  obtain ⟨i,j,n⟩ := exists_pair_ne I
  have k := independent w p s
  refine ⟨F.tau_zero,F.no_statistic (k i j n),?_⟩
  have b := k.obstruction
  unfold Universal at b
  push Not at b
  exact b

end Tori.Circles
end EquivariantThinning
