module

public import Prediction

@[expose] public section

/-!
# Attaining the lower bounds in one window

It suffices for each predictor to answer every request when the other
process is present, and to return the empty result on empty input.
The two predictors need not use extra randomness.
-/

open MeasureTheory MeasurableSpace Set Filter Function TopologicalSpace IIDCloud
open FinitePoissonSplitting
open scoped ENNReal

noncomputable section
namespace PoissonGroups
namespace Marked

variable {Ω S M : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace M]
  [StandardBorelSpace S] [StandardBorelSpace M]
  {ν : Measure S} {ρ : Measure M} [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
  [NullSingletonClass ν] [NullSingletonClass ρ]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {a b : ℝ}
  {X : Ω → Cloud S} {A B : Ω → Cloud (S × M)}


omit [StandardBorelSpace S] [IsProbabilityMeasure μ] in
lemma risk_le {Y : Type*} [MeasurableSpace Y] (T : Ω → Y)
    {f : Cloud S → Y} (mf : Measurable f) : risk μ X T ≤ error μ X T f := by
  apply csInf_le
  · refine ⟨0,?_⟩
    rintro _ ⟨_,_,rfl⟩
    exact measureReal_nonneg
  exact ⟨f,mf,rfl⟩

def Answers (μ : Measure Ω) (X : Ω → Cloud S) (A B : Ω → Cloud (S × M))
    (f : Cloud S → Cloud (S × M)) :=
  ∀ᵐ w ∂μ, X w = ∅ ∨ B w ≠ ∅ → f (X w) = A w

namespace WindowLaw
variable (h : WindowLaw μ ν ρ a b X A B)
  {f g : Cloud S → Cloud (S × M)}
include h

lemma upper_left (p : Answers μ X A B f) :
    error μ X A f ≤ Real.exp (-b) - Real.exp (-(a+b)) := by
  let D := {w | f (X w) ≠ A w}
  have le : μ.real (D ∪ blank X) ≤ μ.real (blank B) := by
    apply real_mono
    filter_upwards [h.split,p] with w hs hp
    rintro (hx|hx)
    · exact Classical.byContradiction fun ne => hx (hp (Or.inr ne))
    change X w = ∅ at hx
    change B w = ∅
    apply erase_eq_empty.mp
    ext z
    have e := (hs z).1
    rw [hx] at e
    simp only [pts_empty,Finset.notMem_empty,false_iff,not_or] at e
    simp [e.2]
  have zero : μ.real (D ∩ blank X) = 0 := by
    have h0 : μ (D ∩ blank X) = 0 := by
      apply measure_mono_null (t := {w | ¬ (X w = ∅ ∨ B w ≠ ∅ → f (X w) = A w)})
        _ (ae_iff.mp p)
      rintro w ⟨hd,hx⟩ hp
      exact hd (hp (Or.inl hx))
    rw [measureReal_def,h0,ENNReal.toReal_zero]
  have e := measureReal_union_add_inter (μ := μ) (s := D) (t := blank X)
    (h.input.measurable (measurableSet_singleton _))
  rw [zero,add_zero,blank_prob h.input] at e
  rw [e,blank_prob h.right] at le
  exact le_sub_iff_add_le.mpr le

theorem attained (mf : Measurable f) (mg : Measurable g)
    (p : Answers μ X A B f) (q : Answers μ X B A g) :
    risk μ X A = Real.exp (-b) - Real.exp (-(a+b)) ∧
    risk μ X B = Real.exp (-a) - Real.exp (-(a+b)) ∧
    risk μ X (fun w => (A w,B w)) =
      Real.exp (-b) + Real.exp (-a) - 2 * Real.exp (-(a+b)) := by
  obtain ⟨l,r,j⟩ := h.lower_bounds
  have u := h.upper_left p
  have v := h.swap.upper_left q
  rw [add_comm b a] at v
  refine ⟨le_antisymm ((risk_le A mf).trans u) l,
    le_antisymm ((risk_le B mg).trans v) r,le_antisymm ?_ j⟩
  apply (risk_le _ (mf.prodMk mg)).trans
  have eq : {w | (f (X w),g (X w)) ≠ (A w,B w)} =
      {w | f (X w) ≠ A w} ∪ {w | g (X w) ≠ B w} := by
    ext w
    simp [Prod.ext_iff]
    tauto
  unfold error
  rw [eq]
  apply (measureReal_union_le _ _).trans
  unfold error at u v
  linarith

end WindowLaw
end Marked
end PoissonGroups
