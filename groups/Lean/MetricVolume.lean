module

public import FullFrames
public import Mathlib.MeasureTheory.Measure.Hausdorff

@[expose] public section

/-!
# Canonical metric volume and its local finiteness and full support
-/

open Metric Set Function MeasureTheory Module Filter TopologicalSpace
open scoped ENNReal NNReal Topology

noncomputable section
namespace Homogeneous

variable {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]

/-- The constant normalizing Hausdorff measure to agree with
Lebesgue measure on Euclidean space of the specified dimension. -/
def normalization (n : ℕ) : ℝ≥0 :=
  Measure.addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin n)))
    μH[finrank ℝ (EuclideanSpace ℝ (Fin n))]

lemma normalization_pos (n : ℕ) : 0 < normalization n :=
  Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _

/-- Metric definition of Riemannian volume. -/
def metricVolume (n : ℕ) (M : Type*) [MetricSpace M] [MeasurableSpace M] [BorelSpace M] :
    Measure M := (normalization n : ℝ≥0∞) • μH[n]

theorem euclidean_volume (n : ℕ) : metricVolume n (EuclideanSpace ℝ (Fin n)) = volume := by
  have h := Measure.isAddLeftInvariant_eq_smul_of_regular
    (volume : Measure (EuclideanSpace ℝ (Fin n)))
    μH[finrank ℝ (EuclideanSpace ℝ (Fin n))]
  unfold metricVolume normalization
  simpa only [finrank_euclideanSpace_fin,Measure.coe_nnreal_smul] using h.symm

lemma volume_invariant (n : ℕ) (g : M ≃ᵢ M) :
    MeasurePreserving g (metricVolume n M) (metricVolume n M) :=
  (g.measurePreserving_hausdorffMeasure n).smul_measure (normalization n : ℝ≥0∞)

namespace ModelAt

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {o : M} {r : ℝ} (P : ModelAt V o r)

omit [BorelSpace M] [MeasurableSpace M] in
lemma inj : InjOn P.q (closedBall o r) := by
  intro x hx y hy e
  have l := P.lower x y hx hy
  rw [e,dist_self,mul_zero] at l
  exact dist_eq_zero.mp (le_antisymm l dist_nonneg)

variable [FiniteDimensional ℝ V]

include P in
lemma finite (hr : 0 < r) : (μH[finrank ℝ V] : Measure M) (closedBall o r) < ∞ := by
  have : Nonempty M := ⟨o⟩
  let := borel V
  have : BorelSpace V := ⟨rfl⟩
  have := FiniteDimensional.proper ℝ V
  let s := closedBall o r
  let p := invFunOn P.q s
  have h := P.inj
  have lip : LipschitzOnWith ⟨D,D_pos.le⟩ p (P.q '' s) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [show p (P.q x) = x from h.leftInvOn_invFunOn hx,
      show p (P.q y) = y from h.leftInvOn_invFunOn hy]
    exact P.lower x y hx hy
  have sub : P.q '' s ⊆ closedBall (P.q o) (D*r) := by
    rintro _ ⟨x,hx,rfl⟩
    exact (P.upper x o hx (by rw [dist_self]; exact hr.le)).trans
      (mul_le_mul_of_nonneg_left (mem_closedBall.mp hx) D_pos.le)
  have hb := lip.hausdorffMeasure_image_le (show 0 ≤ (finrank ℝ V : ℝ) by positivity)
  rw [show p '' (P.q '' s) = closedBall o r from h.leftInvOn_invFunOn.image_image] at hb
  refine lt_of_le_of_lt hb (ENNReal.mul_lt_top ?_ ?_)
  · exact ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.coe_ne_top
  exact lt_of_le_of_lt (measure_mono sub) (isCompact_closedBall _ _).measure_lt_top

include P in
lemma positive (hr : 0 < r) {a : ℝ} (ha : 0 < a) :
    0 < (μH[finrank ℝ V] : Measure M) (ball o a) := by
  let := borel V
  have : BorelSpace V := ⟨rfl⟩
  let s := ball o (min a r)
  have lip : LipschitzOnWith ⟨D,D_pos.le⟩ P.q s := by
    apply LipschitzOnWith.of_dist_le_mul
    exact fun x hx y hy => P.upper x y
      ((lt_min_iff.mp (mem_ball.mp hx)).2.le) ((lt_min_iff.mp (mem_ball.mp hy)).2.le)
  let t := min r (min a r / D)
  have ht : 0 < t := by have := D_pos; unfold t; positivity
  have sub : ball (P.q o) t ⊆ P.q '' s := by
    intro z hz
    obtain ⟨u,v⟩ := lt_min_iff.mp (mem_ball.mp hz)
    obtain ⟨x,hx,dx⟩ := P.lift z u.le
    exact ⟨x,mem_ball.mpr (dx.trans_lt (by
      rw [mul_comm]; exact (lt_div_iff₀ D_pos).mp v)),hx⟩
  have hb := lip.hausdorffMeasure_image_le (show 0 ≤ (finrank ℝ V : ℝ) by positivity)
  have h := ENNReal.mul_pos_iff.mp (((measure_ball_pos _ _ ht).trans_le
    (measure_mono sub)).trans_le hb)
  exact h.2.trans_le (measure_mono (ball_subset_ball (min_le_left _ _)))

end ModelAt

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {r : ℝ}

theorem metric_volume_properties [Nontrivial M] (geo : Geodesic M)
    (models : ∀ o : M, Nonempty (ModelAt V o r)) (hr : 0 < r) :
    let η := metricVolume (finrank ℝ V) M
    IsFiniteMeasureOnCompacts η ∧ η.IsOpenPosMeasure ∧ NullSingletonClass η := by
  have : IsLocallyFiniteMeasure (μH[finrank ℝ V] : Measure M) := by
    constructor
    intro o
    exact ⟨_,closedBall_mem_nhds o hr,(models o).some.finite hr⟩
  have : Measure.IsOpenPosMeasure (μH[finrank ℝ V] : Measure M) := by
    constructor
    rintro U h ⟨o,ho⟩
    obtain ⟨a,ha,sub⟩ := Metric.mem_nhds_iff.mp (h.mem_nhds ho)
    exact ((ModelAt.positive (models o).some hr ha).trans_le (measure_mono sub)).ne'

  have : Nontrivial V := by
    obtain ⟨x,y,hxy⟩ := exists_pair_ne M
    have dp := dist_pos.mpr hxy
    obtain ⟨z,hz,_⟩ := geo x y (min r (dist x y)) (by positivity) (min_le_right _ _)
    obtain ⟨P⟩ := models x
    refine ⟨P.q x,P.q z,fun e => ?_⟩
    have ez : x = z := P.inj (mem_closedBall_self hr.le) (mem_closedBall.mpr
      (by rw [dist_comm,hz]; exact min_le_left _ _)) e
    have hp : 0 < min r (dist x y) := by positivity
    exact hp.ne ((dist_self x).symm.trans (by simpa only [← ez] using hz))
  have : NullSingletonClass (μH[finrank ℝ V] : Measure M) :=
    Measure.nullSingletonClass_hausdorff M (by exact_mod_cast
      (show 0 < finrank ℝ V from finrank_pos))
  refine ⟨IsFiniteMeasureOnCompacts.smul _ ENNReal.coe_ne_top,
    Measure.isOpenPosMeasure_smul _ (ENNReal.coe_ne_zero.mpr (normalization_pos _).ne'),?_⟩
  constructor
  intro x
  simp [metricVolume]

end Homogeneous
