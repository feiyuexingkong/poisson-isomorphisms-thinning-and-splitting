module

public import MonotoneClock
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

/-! # Arrival counts of a space-time Poisson process -/
open MeasureTheory ProbabilityTheory Set Bornology Filter Function
open scoped NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson
open Config

namespace Rain

variable {E : Type*} [MetricSpace E]

def region (A : Set E) (t : ℝ) : Set (E × ℝ) := A ×ˢ Ioc 0 t

def arrivals (A : Set E) (t : ℝ) := Config.count (region A t)

theorem region_bdd {A : Set E} (ba : IsBounded A) (t : ℝ) : IsBounded (region A t) :=
  ba.prod (isCompact_Icc.isBounded.subset Ioc_subset_Icc_self)

theorem arrivals_mono {A : Set E} (ba : IsBounded A) (x : Config (E × ℝ)) :
    Monotone fun t => arrivals A t x := by
  intro a b h
  apply Set.ncard_le_ncard _ (x.locallyFinite (region A b) (region_bdd ba b))
  exact fun z hz => ⟨hz.1,hz.2.1,hz.2.2.1,hz.2.2.2.trans h⟩

variable [MeasurableSpace E]
  {η : Measure E} {ρ : Measure (Config (E × ℝ))}

def base (η : Measure E) : Measure (E × ℝ) :=
  η.prod (volume.restrict (Ioi (0:ℝ)))

omit [MetricSpace E] in
theorem region_meas {A : Set E} (ha : MeasurableSet A) (t : ℝ) :
    MeasurableSet (region A t) := ha.prod measurableSet_Ioc

omit [MetricSpace E] in
theorem region_volume (η : Measure E) (A : Set E) (t : ℝ) :
    (base η (region A t)).toNNReal = t.toNNReal * (η A).toNNReal := by
  rw [base,region,Measure.prod_prod,Measure.restrict_apply measurableSet_Ioc,
    inter_eq_self_of_subset_left Ioc_subset_Ioi_self, Real.volume_Ioc,sub_zero,
    ENNReal.toNNReal_mul, mul_comm]
  rfl

/-- A time recovery formula valid on a single conull set for all t at once. -/
theorem clock (P : Poisson (base η) 1 ρ) {A : ℕ → Set E}
    (ma : ∀ k, MeasurableSet (A k)) (ba : ∀ k, IsBounded (A k))
    (hg : ∀ k, (2:ℝ)^k ≤ η.real (A k)) :
    ∀ᵐ x ∂ρ, ∀ t : ℝ, 0 < t →
      Tendsto (fun k => (arrivals (A k) t x:ℝ)/η.real (A k)) atTop (𝓝 t) := by
  let v := fun k => (η (A k)).toNNReal
  obtain ⟨hp,hv⟩ := geometric_growth (v := v) hg
  refine simultaneous_time (N := fun k => arrivals (A k)) (v := v)
    (fun k => arrivals_mono (ba k)) ?_ ?_ hp hv
  · exact fun k {t} _ => P.mcount _ (region_meas (ma k) t) (region_bdd (ba k) t)
  · intro k t _
    rw [arrivals,P.laws _ (region_meas (ma k) t) (region_bdd (ba k) t),
      one_mul, region_volume]

/-- In particular each point has its exact arrival time given by the
limit of its ancestor ranks divided by the corresponding volumes. -/
theorem every_arrival (P : Poisson (base η) 1 ρ) {A : ℕ → Set E}
    (ma : ∀ k, MeasurableSet (A k)) (ba : ∀ k, IsBounded (A k))
    (hg : ∀ k, (2:ℝ)^k ≤ η.real (A k)) :
    ∀ᵐ x ∂ρ, ∀ z ∈ x.pts, 0 < z.2 →
      Tendsto (fun k => (arrivals (A k) z.2 x:ℝ)/η.real (A k)) atTop (𝓝 z.2) :=
  (clock P ma ba hg).mono fun _ h z _ ht => h z.2 ht

end Rain
end UniversalPoisson
