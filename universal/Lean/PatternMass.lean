module

public import ChangeOne

@[expose] public section

/-! # A uniform price for the two opposite remote counts -/
open Set Function Metric MeasureTheory Filter Bornology
open scoped NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Local
open Config Sites Clusters Levels Frames Codes UniversalPoisson.Tree UniversalPoisson.Tree.Forest

variable {d : ℕ} [NeZero d] {r b : ℝ≥0} {μ ν : Measure (Process d)}

def pm (d : ℕ) (r : ℝ≥0) (n : ℕ) :=
  let m := (r:ℝ)*volume.real (ball (0 : Space d) 1)
  Real.exp (-m) * m^n / n.factorial

omit [NeZero d] in
theorem pm_pos (d : ℕ) (hr : 0 < r) (n : ℕ) : 0 < pm d r n := by
  have v : 0 < volume.real (ball (0 : Space d) 1) :=
    ENNReal.toReal_pos (measure_ball_pos _ _ zero_lt_one).ne' measure_ball_lt_top.ne
  dsimp [pm]
  positivity

omit [NeZero d] in
theorem pm_mass (P : Poisson volume r μ) (s : Space d) (n : ℕ) :
    μ (count (ball s 1) ⁻¹' {n}) = ENNReal.ofReal (pm d r n) := by
  have b : volume (ball s 1) = volume (ball (0 : Space d) 1) := by
    have h := (volume_iso (IsometryEquiv.addLeft s)).measure_preimage
      (s := ball s 1) measurableSet_ball.nullMeasurableSet
    rw [← h]
    congr 1
    ext x
    change dist (s+x) s < 1 ↔ dist x 0 < 1
    rw [dist_eq_norm,add_sub_cancel_left,dist_zero_right]
  rw [P.mass measurableSet_ball isBounded_ball,pm,measureReal_def,b,neg_mul]
  rfl

omit [NeZero d] in
theorem pair_mass (P : Poisson volume r μ) {s t : Space d} (h : Disjoint (ball s 1) (ball t 1))
    (i j : ℕ) : μ (pattern (ball s 1) (ball t 1) i j) =
      ENNReal.ofReal (pm d r i) * ENNReal.ofReal (pm d r j) := by
  have f (s : Space d) (n : ℕ) :
      cut (ball s 1) ⁻¹' (count (ball s 1) ⁻¹' {n}) = count (ball s 1) ⁻¹' {n} := by
    ext x
    simp only [mem_preimage,cut_count (Subset.rfl (s := ball s 1))]
  have g := (P.indep measurableSet_ball measurableSet_ball h).measure_inter_preimage_eq_mul
    _ _ ((P.mcount (ball s 1) measurableSet_ball isBounded_ball) (measurableSet_singleton i))
    ((P.mcount (ball t 1) measurableSet_ball isBounded_ball) (measurableSet_singleton j))
  rw [f,f,pm_mass P,pm_mass P] at g
  exact g

end UniversalPoisson.Local
