module

public import Configurations
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Independence.Basic

@[expose] public section

/-!
# Poisson laws and independent restrictions

Only the one-dimensional count laws on *all* bounded Borel sets are
specified. Independence of arbitrary disjoint restrictions follows
from the void probabilities and two generating classes.
-/

open MeasureTheory Set Metric Bornology Function MeasurableSpace ProbabilityTheory
open scoped NNReal ENNReal

noncomputable section
namespace UniversalPoisson

open Config
variable {E : Type*} [MetricSpace E] [MeasurableSpace E]

/-- A homogeneous Poisson process with intensity r times a reference
measure finite on bounded sets. No coupling of the laws is specified. -/
structure Poisson (η : Measure E) (r : ℝ≥0) (μ : Measure (Config E)) : Prop where
  prob : IsProbabilityMeasure μ
  finite : ∀ B : Set E, IsBounded B → η B ≠ ∞
  mcount : ∀ B : Set E, MeasurableSet B → IsBounded B → Measurable (count B)
  laws : ∀ B : Set E, MeasurableSet B → IsBounded B →
    μ.map (count B) = poissonMeasure (r * (η B).toNNReal)

namespace Poisson
variable {η : Measure E} {r s : ℝ≥0} {μ ν : Measure (Config E)}
variable (P : Poisson η r μ) {A B : Set E}
include P

theorem mass (ha : MeasurableSet A) (ba : IsBounded A) (n : ℕ) :
    μ (count A ⁻¹' {n}) =
      ENNReal.ofReal (Real.exp (-(r:ℝ)*η.real A) *
        ((r:ℝ)*η.real A)^n / n.factorial) := by
  rw [← Measure.map_apply (P.mcount A ha ba) (measurableSet_singleton n),
    P.laws A ha ba, poissonMeasure_singleton, NNReal.coe_mul, neg_mul]
  rfl

theorem avoid (ha : MeasurableSet A) (ba : IsBounded A) :
    μ (miss A) = ENNReal.ofReal (Real.exp (-(r:ℝ)*η.real A)) := by
  have eq : miss A = count A ⁻¹' {0} := by
    ext x
    exact in_miss_iff x ba
  rw [eq,P.mass ha ba]
  simp

theorem avoid_indep (ha : MeasurableSet A) (ba : IsBounded A)
    (hb : MeasurableSet B) (bb : IsBounded B) (hd : Disjoint A B) :
    μ (miss A ∩ miss B) = μ (miss A) * μ (miss B) := by
  rw [← miss_union, P.avoid (ha.union hb) (ba.union bb), P.avoid ha ba,
    P.avoid hb bb, measureReal_union hd hb (P.finite _ ba) (P.finite _ bb),
    mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]

theorem joint (ha : MeasurableSet A) (hb : MeasurableSet B) (hd : Disjoint A B) :
    μ.map (fun x => (cut A x,cut B x)) = (μ.map (cut A)).prod (μ.map (cut B)) := by
  have := P.prob
  have ma := measurable_cut ha
  have mb := measurable_cut hb
  have m := ma.prodMk mb
  refine ext_of_generate_finite (image2 (· ×ˢ ·) (generators E) (generators E))
    (generateFrom_prod_eq span span) (isPi.prod isPi) ?_ ?_
  · rintro _ ⟨_,⟨C,hc,bc,rfl⟩,_,⟨D,hd',bd,rfl⟩,rfl⟩
    have mc := measurable_miss hc bc
    have md := measurable_miss hd' bd
    rw [Measure.map_apply m (mc.prod md), Measure.prod_prod,
      Measure.map_apply ma mc, Measure.map_apply mb md]
    change μ (cut A ⁻¹' miss C ∩ cut B ⁻¹' miss D) = _
    rw [cut_miss,cut_miss]
    exact P.avoid_indep (ha.inter hc) (bc.subset inter_subset_right)
      (hb.inter hd') (bd.subset inter_subset_right)
      (hd.mono inter_subset_left inter_subset_left)
  · rw [Measure.map_apply m MeasurableSet.univ,preimage_univ,← univ_prod_univ, Measure.prod_prod,
      Measure.map_apply ma MeasurableSet.univ,Measure.map_apply mb MeasurableSet.univ]
    simp

theorem indep (ha : MeasurableSet A) (hb : MeasurableSet B) (hd : Disjoint A B) :
    IndepFun (cut A) (cut B) μ := by
  have := P.prob
  exact (indepFun_iff_map_prod_eq_prod_map_map
    (measurable_cut ha).aemeasurable (measurable_cut hb).aemeasurable).mpr (P.joint ha hb hd)

theorem resample (ha : MeasurableSet A) :
    ((μ.map (cut A)).prod μ).map (replaceIn A) = μ := by
  have := P.prob
  have hm := measurable_cut ha
  have hn := measurable_cut ha.compl
  change ((μ.map (cut A)).prod μ).map (Config.join ∘ Prod.map id (cut Aᶜ)) = μ
  rw [← Measure.map_map measurable_join (measurable_id.prodMap hn),
      ← Measure.map_prod_map _ μ measurable_id hn, Measure.map_id,
      ← P.joint ha ha.compl disjoint_compl_right,
      Measure.map_map measurable_join (hm.prodMk hn)]
  have he : Config.join ∘ (fun x => (cut A x,cut Aᶜ x)) = id :=
    funext (replace_self A)
  rw [he,Measure.map_id]

def windows [OpensMeasurableSpace E] (o : E) (p : Poisson η r μ) :
    Windows (window o) μ where
  cut := measurable_window o
  put n := replaceIn (closedBall o (n:ℝ))
  measurable_put _ := measurable_replace measurableSet_closedBall
  agree _ _ h := agree_replace (closedBall_subset_closedBall (Nat.cast_le.mpr h))
  resample _ := p.resample measurableSet_closedBall

end Poisson
end UniversalPoisson
