module

public import ProtectedSection

@[expose] public section

/-!
# Conditional law inside a protected random region

A two-stage integration gives the identity for every measurable,
replacement-stable event. It suffices to integrate first over an
independent copy filling a deterministic outer window.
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
    {C D K : Set E} {A : Set (Config E)} {V : Set (Cloud E)}
    {g : Config E → E ≃ᵢ E}

omit [BorelSpace E] [ProperSpace E] in
lemma splice_integral (P : Poisson η a μ) (mc : MeasurableSet C) (ma : MeasurableSet A) :
    μ A = ∫⁻ X, μ (splice C X ⁻¹' A) ∂μ := by
  have := P.prob
  have split : MeasurePreserving (fun p : Config E × Config E => splice C p.2 p.1)
      (μ.prod μ) μ := by
    have m : MeasurePreserving (cut C) μ (μ.map (cut C)) := ⟨measurable_cut mc,rfl⟩
    have r : MeasurePreserving (replaceIn C) ((μ.map (cut C)).prod μ) μ :=
      ⟨measurable_replace mc,P.resample mc⟩
    exact r.comp (m.prod (MeasurePreserving.id μ))
  exact (split.measure_preimage ma.nullMeasurableSet).symm.trans
    (Measure.prod_apply_symm (split.measurable ma))

lemma chart_independent (P : Poisson η a μ) (md : MeasurableSet D) (bd : IsBounded D)
    (mk : MeasurableSet K) (bk : IsBounded K) (mv : MeasurableSet V)
    (f : E ≃ᵢ E) (sep : Disjoint D (region K f)) :
    μ (miss D ∩ inChart K bk f ⁻¹' V) = μ (miss D) * μ (inChart K bk f ⁻¹' V) := by
  have mf : Measurable (inChart K bk f) := inChart_meas mk bk
    (f.symm.continuous.measurable.comp measurable_snd) measurable_id
  have mr : MeasurableSet (region K f) := mk.preimage f.symm.continuous.measurable
  have h := (P.indep md mr sep).measure_inter_preimage_eq_mul _ _
    (measurable_miss md bd) (mf mv)
  have e : cut (region K f) ⁻¹' (inChart K bk f ⁻¹' V) = inChart K bk f ⁻¹' V := by
    ext X
    have i : inChart K bk f (cut (region K f) X) = inChart K bk f X := by
      ext z
      rw [read_chart,read_chart]
      simp only [cut,mem_inter_iff,region_mem,and_assoc,and_self]
    exact iff_of_eq (congrArg (· ∈ V) i)
  rwa [cut_miss,inter_self,e] at h

variable [NullSingletonClass η]
    (P : Poisson η a μ) (mk : MeasurableSet K) (bk : IsBounded K) (hp : η K ≠ 0)
    (mg : ∀ X ∈ A, MeasurePreserving (g X).symm η η)
    (s : Stable K g A)

def record (K : Set E) (bk : IsBounded K) (g : Config E → E ≃ᵢ E) (X : Config E) :=
  inChart K bk (g X) X

include P mk hp mg s

lemma section_law (mc : MeasurableSet C) (bc : IsBounded C) (h : Buffered C K g A)
    (mv : MeasurableSet V) (X : Config E) :
    μ (splice C X ⁻¹' (A ∩ record K bk g ⁻¹' V)) =
      μ (splice C X ⁻¹' A) * process (onSet η K) (a * η.real K) V := by
  by_cases h0 : cut Cᶜ X ∈ A
  · let f := g (cut Cᶜ X)
    have e : splice C X ⁻¹' (A ∩ record K bk g ⁻¹' V) =
        (splice C X ⁻¹' A) ∩ inChart K bk f ⁻¹' V := by
      ext Y
      exact and_congr_right fun hy => iff_of_eq
        (congrArg (· ∈ V) (section_read s h X Y hy bk))
    have md : MeasurableSet (C \ region K f) :=
      mc.diff (mk.preimage f.symm.continuous.measurable)
    rw [e,section_event s h _ h0,
      chart_independent P md (bc.subset sdiff_subset) mk bk mv f disjoint_sdiff_left,
      (inChart_law P mk bk hp f (mg _ h0)).measure_preimage mv.nullMeasurableSet]
  have e : splice C X ⁻¹' A = ∅ := eq_empty_iff_forall_notMem.mpr fun Y hy =>
    h0 (s _ hy _ (erase_outside h X Y hy)).1
  rw [preimage_inter,e,empty_inter,measure_empty,zero_mul]

theorem buffered_law (mc : MeasurableSet C) (bc : IsBounded C) (h : Buffered C K g A)
    (ma : MeasurableSet A) (mr : Measurable (record K bk g)) (mv : MeasurableSet V) :
    μ (A ∩ record K bk g ⁻¹' V) =
      μ A * process (onSet η K) (a * η.real K) V := by
  have := PoissonGroups.Config.inside_probability hp (P.finite K bk)
  have := process_probability (onSet η K) (mul_nonneg a.coe_nonneg (measureReal_nonneg (μ := η)
    (s := K)))
  rw [splice_integral P mc (ma.inter (mr mv)),splice_integral P mc ma,
    ← lintegral_mul_const' _ _ (measure_ne_top _ _)]
  exact lintegral_congr (section_law P mk bk hp mg s mc bc h mv)

end Homogeneous
