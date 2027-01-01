module

public import OrbitMoments

@[expose] public section

/-!
# Continuity of orbit correlations

Approximate the observable in L¹ by a continuous function. Translating
preserves this error uniformly over the group. Compactness of the sample
space turns the approximating family into a continuous map in the sup norm.
This argument also covers compact groups with no countability assumption.
-/

open MeasureTheory Set Function Filter TopologicalSpace IIDCloud
open scoped Topology
noncomputable section
namespace PoissonGroups
namespace Observable

variable {K S : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [TopologicalSpace S] [CompactSpace S] [T2Space S] [MeasurableSpace S] [BorelSpace S]
    [MulAction K S] [ContinuousSMul K S] {ν : Measure S} [IsProbabilityMeasure ν]
    (A : Observable ν) {T : S → S}

def corr (T : S → S) (k : K) := ∫ x, A.g (k⁻¹ • x) * A.g (T x) ∂ν

variable (K)

theorem continuous_corr [ν.WeaklyRegular]
    (pres : ∀ k : K, MeasurePreserving (fun x : S => k • x) ν ν) (mt : Measurable T) :
    Continuous (A.corr (K := K) T) := by
  have it (k : K) : Integrable (fun x => A.g (k⁻¹ • x) * A.g (T x)) ν :=
    integral_bdd_mul (A.meas.comp (pres k⁻¹).measurable) (fun _ => A.norm _)
      (A.meas.comp mt) (fun _ => A.norm _)
  have ia : Integrable A.g ν := EquivariantThinning.Boxes.int_bdd A.meas A.norm
  apply continuous_iff_continuousAt.mpr
  intro t
  apply Metric.tendsto_nhds.mpr
  intro ε hp
  obtain ⟨g,hg,ig⟩ := ia.exists_boundedContinuous_integral_sub_le
    (show 0 < ε/4 by linarith)
  let d (k : K) (x : S) := ‖A.g (k⁻¹ • x) - g (k⁻¹ • x)‖
  have idiff (k : K) : Integrable (d k) ν :=
    ((pres k⁻¹).integrable_comp (ia.sub ig).norm.aestronglyMeasurable).mpr (ia.sub ig).norm
  have bd (k : K) : ∫ x, d k x ∂ν ≤ ε/4 := by
    have me : Measurable (fun x => ‖A.g x - g x‖) :=
      (A.meas.sub g.continuous.measurable).norm
    exact (integral_preserved (pres k⁻¹) me).le.trans hg
  let Φ : C(K × S, ℝ) := ⟨fun p => g (p.1⁻¹ • p.2),
    g.continuous.comp (continuous_fst.inv.smul continuous_snd)⟩
  have close : ∀ᶠ k in 𝓝 t, dist (Φ.curry k) (Φ.curry t) < ε/4 :=
    Metric.tendsto_nhds.mp (Φ.curry.continuous.tendsto t) _ (by linarith)
  filter_upwards [close] with k hk
  have point (x : S) : ‖A.g (k⁻¹ • x) * A.g (T x) - A.g (t⁻¹ • x) * A.g (T x)‖ ≤
      d k x + d t x + ε/4 := by
    rw [← sub_mul,norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) (A.norm _)).trans ?_
    have b : ‖g (k⁻¹ • x) - g (t⁻¹ • x)‖ ≤ ε/4 := by
      rw [dist_eq_norm] at hk
      exact ((Φ.curry k - Φ.curry t).norm_coe_le_norm x).trans hk.le
    have l1 := norm_sub_le (A.g (k⁻¹ • x) - g (k⁻¹ • x)) (A.g (t⁻¹ • x) - g (t⁻¹ • x))
    have l2 := norm_add_le ((A.g (k⁻¹ • x) - g (k⁻¹ • x)) - (A.g (t⁻¹ • x) - g (t⁻¹ • x)))
      (g (k⁻¹ • x) - g (t⁻¹ • x))
    rw [show (A.g (k⁻¹ • x) - g (k⁻¹ • x)) - (A.g (t⁻¹ • x) - g (t⁻¹ • x)) +
        (g (k⁻¹ • x) - g (t⁻¹ • x)) = A.g (k⁻¹ • x) - A.g (t⁻¹ • x) by ring] at l2
    exact l2.trans (add_le_add l1 b)
  have i1 : Integrable (fun x => d k x + d t x) ν := (idiff k).add (idiff t)
  have i2 : Integrable (fun x => d k x + d t x + ε/4) ν := i1.add (integrable_const _)
  rw [dist_eq_norm,corr,corr,← integral_sub (it k) (it t)]
  refine (norm_integral_le_integral_norm _).trans_lt
    ((integral_mono ((it k).sub (it t)).norm i2 point).trans_lt ?_)
  rw [integral_add i1 (integrable_const _),integral_add (idiff k) (idiff t)]
  simp only [integral_const,probReal_univ,one_smul]
  linarith [bd k,bd t]

end Observable
end PoissonGroups
