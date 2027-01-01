module

public import Triad
public import ZoneCost

@[expose] public section

/-! # Uniform lower bound for each specified pair of trials -/
open Set Function Metric MeasureTheory Filter Bornology
open scoped NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Levels
open Config Sites Clusters

variable {d : ℕ} {r : ℝ≥0} {μ : Measure (Process d)}


open Codes Tree.Forest

variable {w v : State d} {g : Space d ≃ᵢ Space d} {o z : Space d}
    {i j i' j' k : ℕ} {R B : ℝ}

variable [NeZero d] {p q : Space d}

theorem point_lower (P : Poisson volume r μ) (hr : 0 < r) (z : Zones R p q)
    (l : (13*R)^d * rate d k ≤ 1/2) :
    (rate d (k+1))^3/2 * μ.real (hit 0)^3 ≤ (law μ).real (pointCase R p q k) := by
  have := P.prob
  have a : MeasurePreserving (realized d).describe μ (μ.map (realized d).describe) :=
    ⟨(realized d).describe_meas,rfl⟩
  have h : ENNReal.ofReal ((rate d (k+1))^3/2) * μ ((hit 0 ∩ hit p) ∩ hit q) ≤
      law μ (pointCase R p q k) := by
    have m := pointCase_meas R p q k
    rw [law,Measure.prod_apply m,lintegral_map (measurable_measure_prodMk_left m)
      (realized d).describe_meas,← lintegral_indicator_const
      (((hit_meas 0).inter (hit_meas p)).inter (hit_meas q))]
    apply lintegral_mono_ae
    filter_upwards [a.quasiMeasurePreserving.ae (Measure.ae_ae_of_ae_prod (regular P hr))]
      with x hx
    by_cases e : x ∈ (hit 0 ∩ hit p) ∩ hit q
    · rw [indicator_of_mem e]
      obtain ⟨i,b⟩ := hit_number _ _ e.1.1
      obtain ⟨j,c⟩ := hit_number _ _ e.1.2
      obtain ⟨h,f⟩ := hit_number _ _ e.2
      obtain ⟨u,g⟩ := hx.exists
      have v := zone_cost (w := ((realized d).describe x,u)) g z l
        (i := i) (j := j) (j' := h) b c f
      change ENNReal.ofReal ((rate d (k+1))^3/2) ≤
        seeds ℕ (Prod.mk ((realized d).describe x) ⁻¹' pointCase R p q k)
      exact v
    rw [indicator_of_notMem e]
    exact bot_le
  have := law_prob P
  rw [triad P z] at h
  have b := ENNReal.toReal_mono (measure_ne_top _ _) h
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by have u := rate_pos d (k+1); positivity),
    ENNReal.toReal_pow] at b
  exact b

end UniversalPoisson.Levels
