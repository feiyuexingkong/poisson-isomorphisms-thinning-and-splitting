module

public import HazardMean
public import HazardSegmentMoment
public import ThreeColours

@[expose] public section

/-! # From the original renewal law to a prescribed exponential law -/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace RenewalSymmetry.Hazard

open Arrows

variable {F D J : Measure ℝ} {a : ℝ}

theorem GapData.reaches (f : GapData F) (r : Reaches F J) : GapData J := by
  have := f.probability
  exact ⟨r.probability,r.positive f.support,r.ac f.ac,r.moment f.support f.moment⟩

theorem GapData.arrow (f : GapData F) (h : D ≤ F) (ne : D ≠ 0) :
    GapData (gapLaw F D) := by
  have := f.probability
  have := draw_prob h
  have d := decorated h ne
  refine ⟨d.probability,d.support f.support,?_,segment_moment d f.support f.moment⟩
  have y : ((draw F D).restrict right).map Prod.fst ≤ F :=
    le_trans (Measure.map_mono Measure.restrict_le_self measurable_fst) (marginal h).le
  rw [gapLaw,segment_convolution d f.support]
  exact Measure.conv_absolutelyContinuous
    (Measure.conv_absolutelyContinuous (y.absolutelyContinuous.trans f.ac))

theorem renewal_chain (F : Measure ℝ) [IsProbabilityMeasure F]
    (p : ∀ᵐ t ∂F, 0 < t) (ac : F ≪ volume) (m : HasExpMoment F) (ha : 0 < a) :
    ∃ D U V : Measure ℝ, D ≤ F ∧ D ≠ 0 ∧ Reaches (gapLaw F D) U ∧ Reaches U V ∧
      Reaches (exponential a) V ∧ GapData (gapLaw F D) ∧ GapData U ∧ GapData V ∧
      GapData (exponential a) := by
  obtain ⟨D,h,ne,b⟩ := truncate ac
  have := draw_prob h
  have d := decorated h ne
  have f : GapData F := ⟨inferInstance,p,ac,m⟩
  have q := f.arrow h ne
  have := q.probability
  obtain ⟨U,V,r,s,t,_⟩ := continuous_to_exponential q.support (segment_smooth d p b) q.moment ha
  exact ⟨D,U,V,h,ne,r,s,t,q,q.reaches r,(q.reaches r).reaches s,exponential_data ha⟩

theorem renewal_coarsenings (F : Measure ℝ) [IsProbabilityMeasure F]
    (p : ∀ᵐ t ∂F, 0 < t) (ac : F ≪ volume) (m : HasExpMoment F) (ha : 0 < a) :
    letI := exponential_probability ha
    ∃ D U V : Measure ℝ, ∃ h : D ≤ F, ∃ ne : D ≠ 0,
      letI := gapLaw_prob h ne
      ∃ _ : IsProbabilityMeasure U, ∃ _ : IsProbabilityMeasure V,
        GapData (gapLaw F D) ∧ GapData U ∧ GapData V ∧
        Coarsens (gapLaw F D) U ∧ Coarsens U V ∧ Coarsens (exponential a) V := by
  have := exponential_probability ha
  obtain ⟨D,U,V,h,ne,r,s,t,q,u,v,_⟩ := renewal_chain F p ac m ha
  have := gapLaw_prob h ne
  have := u.probability
  have := v.probability
  exact ⟨D,U,V,h,ne,u.probability,v.probability,q,u,v,
    coarsening q.support r,coarsening u.support s,coarsening (exponential_positive ha) t⟩

end RenewalSymmetry.Hazard
