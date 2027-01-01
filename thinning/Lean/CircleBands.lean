module

public import ScheduleThinning
public import EqualCircles

@[expose] public section

/-!
# The exact low-intensity feasible set for independent rotations
-/
open MeasureTheory Set Filter IIDCloud
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Tori.Circles
open Counts TV Bands

variable {m k : ℕ} {a b : ℝ}

lemma orders (hm : 2 ≤ m) : (equal hm).LocalOrders :=
  (equal hm).local_orders (fun i => Coordinates.component_statistic J nonempty i)

theorem sufficient (hm : 2 ≤ m) (ha : 0 < a) (l : a ≤ 1 / m) (hb : 0 ≤ b)
    (h : test m a b) : Feasible (equal hm).law (equal hm).G (pois a) (pois b) :=
  (equal hm).sufficient (orders hm) (weights_eq hm)
    (by simpa only [Fintype.card_fin] using hm) ha
    (by simpa only [Fintype.card_fin] using l) hb
    (by simpa only [Fintype.card_fin] using h)

theorem iff_test (hm : 2 ≤ m) (ha : 0 < a) (l : a ≤ 1 / m) :
    b ∈ feasible hm a ↔ b ∈ Ico 0 a ∧ test m a b :=
  ⟨fun e => ⟨e.1,necessary hm ha l e⟩,
    fun e => ⟨e.1,sufficient hm ha l e.1.1 e.2⟩⟩

theorem bands_eq (hm : 2 ≤ m) (ha : 0 < a) (l : a ≤ 1 / m) :
    feasible hm a = intervals m a := by
  ext b
  rw [iff_test hm ha l,intervals_iff hm ha l]

/-- Theorem 9.2, both directions, on the actual labelled union of circles. -/
theorem bands (hm : 2 ≤ m) (ha : 0 < a) (l : a ≤ 1 / m) :
    (∀ b, b ∈ feasible hm a ↔ b ∈ Ico 0 a ∧
      ∃ k ≤ (m-1)/2, inequalities m a b k) ∧
    feasible hm a = ⋃ k : Fin ((m+1)/2), Icc (lower m a k) (upper m a k) ∧
    (∀ k : Fin ((m+1)/2), lower m a k < upper m a k) ∧
    (∀ i j : Fin ((m+1)/2), i < j → upper m a i < lower m a j) ∧
    IsGreatest (feasible hm a) (upper m a ((m-1)/2)) ∧
    (upper m a ((m-1)/2) = U a ↔ Odd m) := by
  refine ⟨fun b => ?_,bands_eq hm ha l,?_⟩
  · rw [iff_test hm ha l]
    unfold Bands.test
    exact and_congr_right fun _ => exists_congr fun k => and_congr_left fun _ => by omega
  · rw [bands_eq hm ha l]
    exact interval_properties hm ha l

end Tori.Circles
end EquivariantThinning
