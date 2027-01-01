module

public import CertifiedCell

@[expose] public section

/-! # The almost sure geometry of all height levels -/
open Set Function Metric MeasureTheory Filter Bornology
open scoped NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Levels
open Config Sites Clusters

variable {d : ℕ} {r : ℝ≥0} {μ : Measure (Process d)}

open Codes Tree.Forest

def rate (d k : ℕ) : ℝ := ((1/4:ℝ)^d)^k

theorem rate_pos (d k : ℕ) : 0 < rate d k := by unfold rate; positivity

theorem rate_anti (d : ℕ) : Antitone (rate d) := fun _ _ h =>
  pow_le_pow_of_le_one (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) h

theorem rate_le (d k : ℕ) : rate d k ≤ 1 := by
  simpa only [rate,pow_zero] using rate_anti d (Nat.zero_le k)

theorem rate_zero (d : ℕ) [NeZero d] : Tendsto (rate d) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
    (pow_lt_one₀ (by norm_num) (by norm_num) (NeZero.ne d))

def active (w : State d) (k : ℕ) : Set ℕ := {i | w.2 i < rate d k}

theorem active_mono {w : State d} {k l : ℕ} (h : k ≤ l) :
    active w l ⊆ active w k := fun _ a => lt_of_lt_of_le a (rate_anti d h)

theorem active_meas (i k : ℕ) : MeasurableSet {w : State d | i ∈ active w k} :=
  measurableSet_lt ((measurable_pi_apply i).comp measurable_snd) measurable_const

structure Regular (w : State d) : Prop where
  many : w.1.1.pts.Infinite
  far : ∀ i j, i ≠ j → 6 ≤ dist (pt w i) (pt w j)
  heights : ∀ i, 0 < w.2 i ∧ w.2 i < 1
  exists_site : ∀ k, (active w k).Nonempty
  certified : ∀ k (c : Space d), ∃ b, 0 < b ∧ Certified (live w (rate d k)) c b

theorem many_far [NeZero d] (P : Poisson volume r μ) (hr : 0 < r) :
    ∀ᵐ w ∂law μ, w.1.1.pts.Infinite ∧ ∀ i j, i ≠ j → 6 ≤ dist (pt w i) (pt w j) := by
  let D := {a : Data (Space d) | a.1.pts.Infinite ∧ ∀ i j : ℕ, i ≠ j →
    6 ≤ dist (numbered 0 a.1 i) (numbered 0 a.1 j)}
  have m : MeasurableSet D := by
    have first : MeasurableSet {a : Data (Space d) | a.1.pts.Infinite} :=
      infinite_meas.preimage measurable_fst
    unfold D
    rw [ofPred_and]
    refine first.inter ?_
    have mi (i : ℕ) : Measurable (fun a : Data (Space d) => numbered 0 a.1 i) :=
      (numbered_meas 0).comp (measurable_fst.prodMk measurable_const)
    rw [ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    rw [ofPred_forall]
    apply MeasurableSet.iInter
    intro j
    exact (MeasurableSet.const _).imp (measurableSet_le measurable_const ((mi i).dist (mi j)))
  have h : ∀ᵐ a ∂μ.map (realized d).describe, a ∈ D := by
    apply (ae_map_iff (realized d).describe_meas.aemeasurable m).mpr
    filter_upwards [plentiful P hr] with x hx
    refine ⟨hx,fun i j ne => ?_⟩
    have u (i : ℕ) := ((realized d).holder_occupied (numbered_good 0
      (x := (realized d).active x) hx i).1).1
    exact (rule d).far _ _ (u i) _ (u j) ((numbered_injective 0
      (x := (realized d).active x) hx).ne ne)
  exact Measure.quasiMeasurePreserving_fst.ae h

theorem regular [NeZero d] (P : Poisson volume r μ) (hr : 0 < r) :
    ∀ᵐ w ∂law μ, Regular w := by
  have h (i : ℕ) : ∀ᵐ u ∂seeds ℕ, 0 < u i ∧ u i < 1 :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ => unitLaw) i).quasiMeasurePreserving.ae unit_seed
  have hv : ∀ᵐ w ∂law μ, ∀ i, 0 < w.2 i ∧ w.2 i < 1 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_all_iff.mpr h)
  have a (k : ℕ) := all_certified P hr (rate_pos d k) (rate_le d k)
  filter_upwards [many_far P hr,hv,ae_all_iff.mpr a] with w hw v g
  refine ⟨hw.1,hw.2,v,fun k => ?_,g⟩
  obtain ⟨b,hb,t⟩ := g k 0
  let e := EuclideanSpace.basisFun (Fin d) ℝ 0
  have n : dist (b • e) 0 = b := by
    rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hb,
      (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.norm_eq_one,mul_one]
  obtain ⟨_,⟨i,hi,_⟩,_⟩ := t _ n
  exact ⟨i,hi⟩

namespace Regular
variable {w : State d} (h : Regular w)
include h

theorem all (i : ℕ) : i ∈ active w 0 := by simpa [active,rate] using (h.heights i).2

theorem dies [NeZero d] (i : ℕ) : ∀ᶠ k in atTop, i ∉ active w k :=
  ((rate_zero d).eventually (gt_mem_nhds (h.heights i).1)).mono fun _ l => not_lt.mpr l.le

theorem points (i : ℕ) : pt w i ∈ w.1.1.pts := (numbered_good 0 h.many i).1

theorem injective : Injective (pt w) := numbered_injective 0 h.many

theorem limited {A : Set (Space d)} (b : IsBounded A) : (pt w ⁻¹' A).Finite :=
  ((w.1.1.locallyFinite A b).preimage h.injective.injOn).subset fun i hi => ⟨h.points i,hi⟩

end Regular
end UniversalPoisson.Levels
