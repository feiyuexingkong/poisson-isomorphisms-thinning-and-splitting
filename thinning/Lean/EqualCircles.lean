module

public import BandNecessity
public import IndependentCircles
public import BandIntervals

@[expose] public section

/-!
# Bounds on feasible intensities for equally weighted, independently rotating circles
-/
open MeasureTheory Set Filter IIDCloud
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Tori.Circles
open Counts TV Bands

variable {m k : ℕ} {a b : ℝ}

def equal (hm : 2 ≤ m) :=
  model (fun _ : Fin m => (1:ℝ)/m) (fun _ => div_pos zero_lt_one (card_pos hm)) (by
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      mul_div_cancel₀ _ (card_pos hm).ne'])

lemma rotations (hm : 2 ≤ m) : (equal hm).IndependentRotations :=
  independent _ _ _

lemma weights_eq (hm : 2 ≤ m) : (equal hm).EqualWeights := by
  intro i
  rw [Fintype.card_fin]
  rfl

def feasible (hm : 2 ≤ m) (a : ℝ) :=
  {b ∈ Ico 0 a | Feasible (equal hm).law (equal hm).G (pois a) (pois b)}

theorem outer (hm : 2 ≤ m) (ha : 0 < a) (u : a ≤ 1) (e : b ∈ feasible hm a) :
    Int.fract (scale m a b) ≤ 1/2 + tail (pois a) 3 / (m * orbit m a 2) := by
  simpa only [Fintype.card_fin] using (rotations hm).outer (weights_eq hm)
    (by simpa only [Fintype.card_fin] using hm) ha u e.1.1 e.1.2 e.2

theorem necessary (hm : 2 ≤ m) (ha : 0 < a) (l : a ≤ 1 / m)
    (e : b ∈ feasible hm a) : test m a b := by
  simpa only [Fintype.card_fin] using (rotations hm).necessary (weights_eq hm)
    (by simpa only [Fintype.card_fin] using hm) ha (by simpa only [Fintype.card_fin] using l)
    e.1.1 e.1.2 e.2

theorem subset (hm : 2 ≤ m) (ha : 0 < a) (l : a ≤ 1 / m) :
    feasible hm a ⊆ intervals m a :=
  fun _ h => (intervals_iff hm ha l).mpr ⟨h.1,necessary hm ha l h⟩

end Tori.Circles
end EquivariantThinning
