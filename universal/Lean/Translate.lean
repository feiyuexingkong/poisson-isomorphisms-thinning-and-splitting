module

public import Stabilise
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.MetricSpace.Isometry

@[expose] public section

/-!
# The centered coding-window convention

The output is initially specified only on the open unit ball. The
translation identities may hold on different conull sets for each
fixed translation. No condition on completions is added to those identities.
-/

open Set Metric Bornology Filter Function MeasureTheory
open scoped NNReal

noncomputable section
namespace UniversalPoisson
variable {E : Type*} [NormedAddCommGroup E]

namespace Config
theorem translated_bounded (a : E) {A : Set E} (ba : IsBounded A) :
    IsBounded ((fun z => a + z) ⁻¹' A) := by
  obtain ⟨r,hr⟩ := (isBounded_iff_subset_closedBall a).mp ba
  refine (isBounded_iff_subset_closedBall (0:E)).mpr ⟨r, fun z hz => ?_⟩
  have ht : dist (a + z) a ≤ r := mem_closedBall.mp (hr hz)
  have he := dist_add_left a z (0:E)
  rw [add_zero] at he
  exact mem_closedBall.mpr (he ▸ ht)

/-- Translate the input by a. -/
def translate (a : E) (x : Config E) : Config E where
  pts := (fun z => a + z) '' x.pts
  locallyFinite B hb := by
    have h := x.locallyFinite _ (translated_bounded a hb)
    exact (h.image (fun z => a + z)).subset (by
      rintro z ⟨⟨w, hw, rfl⟩,hb⟩
      exact ⟨w,⟨hw,hb⟩,rfl⟩)

theorem translate_mem (a z : E) (x : Config E) :
    z ∈ (translate a x).pts ↔ -a + z ∈ x.pts := by
  change z ∈ (fun w => a + w) '' x.pts ↔ _
  constructor
  · rintro ⟨w,hw,rfl⟩
    simpa using hw
  · exact fun h => ⟨_,h,add_neg_cancel_left a z⟩

theorem translate_miss (a : E) (A : Set E) :
    translate a ⁻¹' miss A = miss ((fun z => a + z) ⁻¹' A) := by
  ext x
  simp only [mem_preimage,in_miss,translate]
  rw [← image_inter_preimage, image_eq_empty]

theorem eq_on {x y : Config E} {A : Set E} (h : cut A x = cut A y)
    {z : E} (hz : z ∈ A) : z ∈ x.pts ↔ z ∈ y.pts := by
  have he := congrArg (fun w => z ∈ w.pts) h
  simpa only [cut,mem_inter_iff,hz,and_true,eq_iff_iff] using he

theorem eq_cut {x y : Config E} {A : Set E}
    (h : ∀ z ∈ A, z ∈ x.pts ↔ z ∈ y.pts) : cut A x = cut A y := by
  apply ext
  ext z
  simp only [cut,mem_inter_iff]
  exact and_congr_left (fun hz => h z hz)

theorem translate_reads (a : E) {B : Set E} (bb : IsBounded B) (x : Config E) :
    ReadsAt (window 0) (cut B ∘ translate a) x := by
  obtain ⟨k,hk⟩ := sub_ball 0 (translated_bounded a bb)
  refine ⟨k,fun z hz => eq_cut fun u hu => ?_⟩
  rw [translate_mem,translate_mem]
  apply eq_on hz
  apply hk
  change a + (-a + u) ∈ B
  simpa using hu

theorem untranslate_unit {a : E} {x y : Config E}
    (h : cut (ball 0 1) (translate (-a) x) = cut (ball 0 1) (translate (-a) y)) :
    cut (ball a 1) x = cut (ball a 1) y := by
  refine eq_cut fun z hz => ?_
  have hq : -a + z ∈ ball 0 1 := by
    have he := dist_add_left (-a) z a
    rw [neg_add_cancel] at he
    exact mem_ball.mpr (he.symm ▸ mem_ball.mp hz)
  simpa only [translate_mem,neg_neg,add_neg_cancel_left] using eq_on h hq

variable [MeasurableSpace E] [BorelSpace E]

theorem measurable_translate (a : E) : Measurable (translate a) := by
  apply measurable_generateFrom (s := generators E)
  rintro _ ⟨A,ha,ba,rfl⟩
  rw [translate_miss]
  exact measurable_miss ((show Measurable (fun z : E => a + z) from (isometry_add_left a).continuous.measurable) ha) (translated_bounded a ba)

end Config

open Config
variable [MeasurableSpace E] [BorelSpace E]
  {η : Measure E} {r : ℝ≥0} {μ : Measure (Config E)}

/-- Finite coding at the origin, with arbitrary completions and open balls. -/
def Centered (μ : Measure (Config E)) (F : Config E → Config E) : Prop :=
  ∀ᵐ x ∂μ, ReadsAt (fun n : ℕ => cut (ball 0 (n:ℝ))) (cut (ball 0 1) ∘ F) x

/-- Translation equivariance only, a consequence of full isometry equivariance. -/
def Commuting (μ : Measure (Config E)) (F : Config E → Config E) : Prop :=
  ∀ a : E, ∀ᵐ x ∂μ, F (translate a x) = translate a (F x)

theorem Poisson.stationary [η.IsAddLeftInvariant] (P : Poisson η r μ) (a : E) :
    MeasurePreserving (translate a) μ μ := by
  have := P.prob
  refine ⟨measurable_translate a, Config.law_ext fun B hb bb => ?_⟩
  rw [Measure.map_apply (measurable_translate a) (measurable_miss hb bb),
    translate_miss,P.avoid ((show Measurable (fun z : E => a + z) from (isometry_add_left a).continuous.measurable) hb)
      (translated_bounded a bb), P.avoid hb bb,measureReal_def,measure_preimage_add]
  rfl

end UniversalPoisson
