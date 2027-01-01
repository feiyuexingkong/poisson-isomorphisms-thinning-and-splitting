module

public import ClusterPattern

@[expose] public section

/-!
# A strictly positive chance of recognizing a site near any given location
-/
open MeasureTheory Set Function Metric Filter Bornology
open scoped Topology ENNReal NNReal
noncomputable section
namespace UniversalPoisson.Clusters
open Config Sites

variable {d : ℕ} [NeZero d] {r : ℝ≥0} {μ : Measure (Process d)}

def testBall (o : Space d) := ball o (1/2+47)

def hit (o : Space d) : Set (Process d) :=
  {x | ∃ c ∈ ((realized d).active x).pts, dist c o < 1/2}

theorem hit_meas (o : Space d) : MeasurableSet (hit o) :=
  point_exists (P := fun w => dist w.2 o < 1/2) (realized d).active_meas
    (measurableSet_lt (measurable_snd.dist measurable_const) measurable_const)

theorem hit_depends (o : Space d) :
    cut (testBall o) ⁻¹' hit o = hit o := by
  ext x
  have e : cut (testBall o) (cut (testBall o) x) = cut (testBall o) x := by
    apply eq_cut
    exact fun _ hz => ⟨fun h => h.1,fun h => ⟨h,hz⟩⟩
  have a := local_active (o := o) (R := 1/2) e
  exact ⟨fun ⟨c,h,t⟩ => ⟨c,(eq_on a (mem_ball.mpr t)).mp h,t⟩,
    fun ⟨c,h,t⟩ => ⟨c,(eq_on a (mem_ball.mpr t)).mpr h,t⟩⟩

omit [NeZero d] in
theorem test_pos (o : Space d) : 0 < volume (testBall o) :=
  measure_ball_pos volume _ (by norm_num : (0 : ℝ) < 1/2+47)

omit [NeZero d] in
theorem test_fin (o : Space d) : volume (testBall o) ≠ ∞ :=
  measure_ball_lt_top.ne

theorem sample_positive (o : Space d) :
    0 < (IIDCloud.iid (normalized volume (testBall o)) (arms d + 1 + 1)).map draw (hit o) := by
  rw [Measure.map_apply draw_meas (hit_meas o)]
  obtain ⟨w,h⟩ := pattern_at o
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp ((Pattern.open_set o).mem_nhds h)
  have m : ball w ε ⊆ draw ⁻¹' hit o := by
    intro v hv
    have a : Pattern o v := he hv
    exact ⟨_,a.site,a.loc⟩
  have : IsProbabilityMeasure (normalized volume (testBall o)) :=
    normalized_probability (test_pos o).ne' (test_fin o)
  apply lt_of_lt_of_le _ (measure_mono m)
  rw [ball_pi w hε,IIDCloud.iid,Measure.pi_pi]
  apply pos_iff_ne_zero.mpr
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  rw [normalized,smul_apply,smul_eq_mul,Measure.restrict_apply measurableSet_ball]
  have h' : w i ∈ ball (w i) ε ∩ testBall o :=
    ⟨mem_ball_self hε,mem_ball.mpr ((h.bounded i).trans (by norm_num))⟩
  exact mul_ne_zero (ENNReal.inv_ne_zero.mpr (test_fin o))
    ((isOpen_ball.inter isOpen_ball).measure_pos volume ⟨_,h'⟩).ne'

theorem hit_positive (P : Poisson volume r μ) (hr : 0 < r) (o : Space d) :
    0 < μ (hit o) := by
  let n := arms d + 1 + 1
  have ma : MeasurableSet (testBall o) := measurableSet_ball
  have ba : IsBounded (testBall o) := isBounded_ball
  have m : 0 < μ (count (testBall o) ⁻¹' {n}) := by
    rw [P.mass ma ba n,ENNReal.ofReal_pos]
    have hp : 0 < volume.real (testBall o) := ENNReal.toReal_pos (test_pos o).ne' (test_fin o)
    have hpr : (0 : ℝ) < r := hr
    positivity
  have g : 0 < layer μ (testBall o) n (hit o) := by
    rw [P.layer_iid ma ba (test_pos o).ne' n,smul_apply,smul_eq_mul]
    exact ENNReal.mul_pos m.ne' (sample_positive o).ne'
  rw [layer_apply ma n (hit_meas o),hit_depends] at g
  exact g.trans_le (measure_mono inter_subset_left)

end UniversalPoisson.Clusters
