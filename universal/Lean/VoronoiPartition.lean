module

public import SiteExistence
public import ProbabilityConstruction
public import Mathlib.Geometry.Euclidean.PerpBisector
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

/-!
# Strict Voronoi cells of a locally finite configuration

The cells need only cover a fresh Poisson sample. They omit all
ties, which lie in a countable union of proper affine subspaces.
-/
open Set Function Metric MeasureTheory Filter Bornology
open scoped NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Voronoi
open Config Sites Clusters

variable {d : ℕ} {r : ℝ≥0} {μ : Measure (Process d)}

def cell (x : Process d) (c : Space d) : Set (Space d) :=
  {z | ¬ ∃ u ∈ x.pts, u ≠ c ∧ dist z u ≤ dist z c}

theorem mem_cell {x : Process d} {c z : Space d} :
    z ∈ cell x c ↔ ∀ u ∈ x.pts, u ≠ c → dist z c < dist z u := by
  simp [cell]

theorem graph : MeasurableSet {p : (Process d × Space d) × Space d |
    p.2 ∈ cell p.1.1 p.1.2} :=
  (point_exists (P := fun a : ((Process d × Space d) × Space d) × Space d =>
    a.2 ≠ a.1.1.2 ∧ dist a.1.2 a.2 ≤ dist a.1.2 a.1.1.2)
    measurable_fst.fst ((measurableSet_eq_fun measurable_snd measurable_fst.fst.snd).compl.inter
      (measurableSet_le (measurable_fst.snd.dist measurable_snd)
        (measurable_fst.snd.dist measurable_fst.fst.snd)))).compl

theorem cell_meas (x : Process d) (c : Space d) : MeasurableSet (cell x c) :=
  graph.preimage (measurable_const (a := (x,c)) |>.prodMk measurable_id)

theorem null_avoid (P : Poisson volume r μ) {A : Set (Space d)} (ma : MeasurableSet A)
    (na : volume A = 0) : ∀ᵐ x ∂μ, ∀ z ∈ x.pts, z ∉ A := by
  have := P.prob
  have part (n : ℕ) : ∀ᵐ x ∂μ, x ∈ miss (A ∩ closedBall 0 (n:ℝ)) := by
    have m := ma.inter (measurableSet_closedBall (x := 0) (ε := (n:ℝ)))
    have b := isBounded_closedBall.subset (inter_subset_right (s := A)
      (t := closedBall 0 (n:ℝ)))
    have h := measure_mono_null inter_subset_left (t := A) (s := A ∩ closedBall 0 (n:ℝ)) na
    apply (ae_iff_prob_eq_one (p := fun x => x ∈ miss (A ∩ closedBall 0 (n:ℝ)))
      (measurableSet_setOfPred.mp (measurable_miss m b))).mpr
    change μ (miss _) = 1
    simp [P.avoid m b,measureReal_def,h]
  filter_upwards [ae_all_iff.mpr part] with x hx z hz h
  obtain ⟨n,hn⟩ := exists_nat_gt (dist z 0)
  exact notMem_empty z ((in_miss x).mp (hx n) ▸
    (show z ∈ x.pts ∩ (A ∩ closedBall 0 (n:ℝ)) from ⟨hz,h,mem_closedBall.mpr hn.le⟩))

theorem no_tie (P : Poisson volume r μ) (u v : Space d) :
    ∀ᵐ x ∂μ, ∀ z ∈ x.pts, dist z u = dist z v → u = v := by
  by_cases e : u = v
  · exact Eventually.of_forall fun _ _ _ _ => e
  have n : volume {z | dist z u = dist z v} = 0 := by
    have eq : {z | dist z u = dist z v} =
        (AffineSubspace.perpBisector u v : Set (Space d)) :=
      Set.ext fun _ => AffineSubspace.mem_perpBisector_iff_dist_eq.symm
    rw [eq]
    exact Measure.addHaar_affineSubspace volume _ (mt AffineSubspace.perpBisector_eq_top.mp e)
  filter_upwards [null_avoid P (measurableSet_eq_fun (measurable_id.dist measurable_const)
    (measurable_id.dist measurable_const)) n] with x h z hz eq
  exact (h z hz eq).elim

theorem partition (P : Poisson volume r μ) {x : Process d} (h : x.pts.Infinite) :
    Tree.Partition μ (cell x) (numbered 0 x) where
  sets _ := cell_meas _ _
  disjoint := by
    intro i j ne
    have n := (numbered_injective 0 h).ne ne
    exact Set.disjoint_left.mpr fun _ a b =>
      (mem_cell.mp a _ (numbered_good 0 h j).1 n.symm).asymm
        (mem_cell.mp b _ (numbered_good 0 h i).1 n)
  covers := by
    have nt (i j : ℕ) := no_tie P (numbered 0 x i) (numbered 0 x j)
    filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (nt i))] with y hy z hz
    let c := numbered z x 0
    obtain ⟨hc,pc⟩ := numbered_good z h 0
    refine ⟨position 0 x c,?_⟩
    rw [numbered_of_mem 0 hc,mem_cell]
    intro u hu ne
    rcases lt_trichotomy (dist z c) (dist z u) with l|e|g
    · exact l
    · have a := hy (position 0 x c) (position 0 x u) z hz
      rw [numbered_of_mem 0 hc,numbered_of_mem 0 hu] at a
      exact (ne (a e).symm).elim
    have b := position_lt z x hu (q := c) (Or.inl (by rwa [dist_comm u,dist_comm c]))
    rw [show position z x c = 0 from pc] at b
    exact (Nat.not_lt_zero _ b).elim

end UniversalPoisson.Voronoi
