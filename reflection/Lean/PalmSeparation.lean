module

public import PalmWindows
public import Mathlib.MeasureTheory.Function.FactorsThrough
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

@[expose] public section

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry.Palm


open MeasurableSpace

namespace Completion

variable {X B Y : Type*} [MeasurableSpace X] [StandardBorelSpace X]
  [MeasurableSpace B] [CountablySeparated B]
  [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]

/-- Separate two sets of observation values. Images need not be Borel. -/
lemma separate {w : X → B} (hw : Measurable w) {s t : Set X}
    (hs : MeasurableSet s) (ht : MeasurableSet t)
    (h : ∀ x ∈ s, ∀ y ∈ t, w x ≠ w y) :
    ∃ C : Set B, MeasurableSet C ∧ (∀ x ∈ s, w x ∈ C) ∧ (∀ y ∈ t, w y ∉ C) := by
  obtain ⟨τ,_,_,_⟩ := exists_opensMeasurableSpace_of_countablySeparated B
  have dis : Disjoint (w '' s) (w '' t) := by
    rw [disjoint_left]
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
    exact h x hx y hy eq.symm
  obtain ⟨C,hsC,htC,mC⟩ :=
    (hs.analyticSet_image hw).measurablySeparable (ht.analyticSet_image hw) dis
  exact ⟨C,mC,fun x hx => hsC ⟨x,hx,rfl⟩,fun y hy => disjoint_left.mp htC ⟨y,hy,rfl⟩⟩

lemma factor {w : X → B} (hw : Measurable w) {f : X → Y} (hf : Measurable f)
    (h : ∀ x y, w x = w y → f x = f y) : ∃ g : B → Y, Measurable g ∧ f = g ∘ w := by
  have m : Measurable[MeasurableSpace.comap w ‹MeasurableSpace B›] f := by
    intro U hU
    obtain ⟨C,mC,u,v⟩ := separate hw (hf hU) (hf hU).compl (by
      intro x hx y hy e
      exact hy (show f y ∈ U by rw [← h x y e]; exact hx))
    refine ⟨C,mC,?_⟩
    ext x
    exact ⟨fun hx => Classical.byContradiction fun hy => v x hy hx,u x⟩
  exact m.exists_eq_measurable_comp

/-- Extend a certified local value to a partial Borel rule. Every accepted
observation is correct for *all* good completions. Every certified
observation is accepted. The certificate itself may use the entire sample. -/
theorem certify {w : X → B} (hw : Measurable w) {f : X → Y} (hf : Measurable f)
    {S C : Set X} (hS : MeasurableSet S) (hC : MeasurableSet C) (hc : C ⊆ S)
    (h : ∀ x ∈ C, ∀ y ∈ S, w x = w y → f x = f y) :
    ∃ g : B → Y, ∃ U : Set B, Measurable g ∧ MeasurableSet U ∧
      (∀ x ∈ C, w x ∈ U) ∧ (∀ y ∈ S, w y ∈ U → g (w y) = f y) := by
  have := hC.standardBorel
  have mv : Measurable (Subtype.val : C → X) := measurable_subtypeVal
  obtain ⟨g,mg,eg⟩ := factor (hw.comp mv)
    (hf.comp mv)
    (fun x y e => h x x.2 y (hc y.2) e)
  have a : ∀ x ∈ C, g (w x) = f x := fun x hx => (congrFun eg ⟨x,hx⟩).symm
  obtain ⟨U,mU,hU,hV⟩ := separate hw hC
    (hS.inter (measurableSet_eq_fun (mg.comp hw) hf).compl) (by
      intro x hx y hy e
      apply hy.2
      change g (w y) = f y
      rw [← e,a x hx,h x hx y hy.1 e])
  exact ⟨g,U,mg,mU,hU,fun y hy hu => Classical.byContradiction fun he => hV y ⟨hy,he⟩ hu⟩

end Completion
end RenewalSymmetry.Palm
