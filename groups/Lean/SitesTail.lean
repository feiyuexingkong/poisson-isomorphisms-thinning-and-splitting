module

public import LocalTrials

@[expose] public section

/-!
# Infinitely many sites and the volume tail
-/

open MeasureTheory MeasurableSpace Set Filter Function TopologicalSpace Metric Bornology
open UniversalPoisson UniversalPoisson.Config FinitePoissonSplitting
open scoped ENNReal NNReal

noncomputable section
namespace Homogeneous
open IIDCloud
variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [ProperSpace E]
variable {η : Measure E} {a : ℝ≥0} {μ : Measure (Config E)}
  {A B : Set E} {C D : Set (Config E)}

variable {S : Scene η} {f : Config E → Config E} {R d : ℝ}
namespace StationarySites
variable (h : StationarySites S f R) (P : Poisson η a μ)
    (hd : 0 < d) (pos : μ {X | ∃ q ∈ (f X).pts, dist q S.o ≤ d} ≠ 0)
include h P pos

omit [ProperSpace E] in
lemma empty_lt_one : μ.real (emptyAt f d S.o) < 1 := by
  have := P.prob
  have hp : 0 < μ.real (emptyAt f d S.o)ᶜ := by
    refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
    exact ne_of_gt ((pos_of_ne_zero pos).trans_le (measure_mono (by
      rintro X ⟨q,hq,hx⟩ hm
      exact hx.not_gt ((empty_iff.mp hm) _ hq))))
  rw [probReal_compl_eq_one_sub (h.measurable_empty _ _)] at hp
  linarith

include hd

theorem plentiful [NoncompactSpace E] :
    ∀ᵐ X ∂μ, (f X).pts.Infinite := by
  have := P.prob
  have nn (b : ℝ) : ∀ᵐ X ∂μ, ¬ (f X).pts ⊆ closedBall S.o b := by
    let D := {X | (f X).pts ⊆ closedBall S.o b}
    have bd (n : ℕ) : μ.real D ≤ μ.real (emptyAt f d S.o)^n := by
      obtain ⟨T,ht,hb,he⟩ := S.far_pack (add_pos h.hr hd) (b+d) n
      rw [← he,← h.trials_real P ht]
      refine measureReal_mono ?_ (measure_ne_top _ _)
      intro X hx
      refine mem_iInter₂.mpr fun x hm => empty_iff.mpr fun y hy => ?_
      linarith [mem_closedBall.mp (hx hy),hb x hm,dist_triangle x y S.o,dist_comm x y]
    have hu : μ.real D ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one measureReal_nonneg
        (h.empty_lt_one P pos)) bd
    have hD : μ D = 0 := (ENNReal.toReal_eq_zero_iff (μ D)).mp
      (le_antisymm hu measureReal_nonneg) |>.resolve_right (measure_ne_top _ _)
    exact measure_eq_zero_iff_ae_notMem.mp hD
  filter_upwards [ae_all_iff.mpr fun n : ℕ => nn n] with X hx
  intro hf
  obtain ⟨b,hb⟩ := hf.isBounded.subset_closedBall S.o
  obtain ⟨n,hn⟩ := exists_nat_gt b
  exact hx n (hb.trans (closedBall_subset_closedBall hn.le))

theorem empty_tail [η.IsOpenPosMeasure] :
    ∃ c : ℝ, 0 < c ∧ ∀ (x : E) (u : ℝ), 2*d ≤ u →
      μ.real (emptyAt f u x) ≤ Real.exp (-c * S.vol (u/2)) := by
  have := P.prob
  have := finite_compacts P
  have hs := add_pos h.hr hd
  let v := S.vol (2*(R+d))
  have hv : 0 < v := S.vol_pos (by positivity)
  let e := μ.real (emptyAt f d S.o)
  have he : 0 < 1-e := sub_pos.mpr (h.empty_lt_one P pos)
  refine ⟨(1-e)/v,div_pos he hv,?_⟩
  intro x u hu
  obtain ⟨T,ht,hb,_,hm⟩ := S.net hs (u/2)
  have sub : emptyAt f u S.o ⊆ multiple f d T := by
    intro X hx
    refine mem_iInter₂.mpr fun y hy => empty_iff.mpr fun z hz => ?_
    linarith [mem_closedBall.mp (hb hy),dist_triangle z y S.o,(empty_iff.mp hx) z hz]
  rw [measureReal_def,h.empty_prob P]
  change μ.real (emptyAt f u S.o) ≤ _
  refine (measureReal_mono sub).trans ?_
  rw [h.trials_real P ht]
  have bound : e ≤ Real.exp (-(1-e)) := by linarith [Real.add_one_le_exp (-(1-e))]
  have b : S.vol (u/2) / v ≤ T.card := (div_le_iff₀ hv).mpr hm
  refine (pow_le_pow_left₀ measureReal_nonneg bound _).trans ?_
  rw [← Real.exp_natCast_mul,Real.exp_le_exp]
  have e1 : -((1-e)/v)*S.vol (u/2) = -(1-e)*(S.vol (u/2)/v) := by ring
  rw [e1,mul_comm (T.card : ℝ)]
  exact mul_le_mul_of_nonpos_left b (by linarith)

end StationarySites
end Homogeneous
