module

public import FamilyKernel

@[expose] public section

/-!
# Pointwise prediction errors from swaps

Two observations of a configuration may have exactly the same input
window but different local outputs. All null-set modifications are
allowed in the prediction inequality. Only equality of the two marginal
laws, not independence, is needed.
-/
open MeasureTheory Set Filter Function
noncomputable section
namespace UniversalPoisson
namespace Radius

variable {Ω X I D : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  [MeasurableSpace I] [MeasurableSpace D] [MeasurableEq D]
  {μ : Measure Ω} {ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {x y : Ω → X} {W : X → I} {F : X → D}

omit [IsProbabilityMeasure ν] in
/-- A lower bound valid for every predictor, paying explicitly for any
failure of the two observations to coincide. -/
theorem swap_error (hx : MeasurePreserving x μ ν) (hy : MeasurePreserving y μ ν)
    (hw : Measurable W) (hf : Measurable F) (f : I → D) (mf : Measurable f) :
    μ.real {z | F (x z) ≠ F (y z)} ≤
      μ.real {z | W (x z) ≠ W (y z)} + 2 * ν.real {a | f (W a) ≠ F a} := by
  let A := {a | f (W a) ≠ F a}
  have ha : MeasurableSet A := (measurableSet_eq_fun (mf.comp hw) hf).compl
  let B := {z | W (x z) ≠ W (y z)}
  have sub : {z | F (x z) ≠ F (y z)} ⊆ B ∪ (x ⁻¹' A ∪ y ⁻¹' A) := by
    intro z hz
    by_contra h
    simp only [A,B,mem_union,mem_preimage,mem_ofPred_eq,not_or,ne_eq,not_not] at h
    exact hz (h.2.1.symm.trans ((congrArg f h.1).trans h.2.2))
  refine (measureReal_mono sub).trans ((measureReal_union_le _ _).trans ?_)
  refine add_le_add le_rfl ((measureReal_union_le _ _).trans ?_)
  rw [hx.measureReal_preimage ha.nullMeasurableSet,hy.measureReal_preimage ha.nullMeasurableSet,
    two_mul]

/-- If a decoder reads a child count given only the parent total and
the local output, equal parent totals and different child counts
force different local outputs. This covers arbitrary encodings of
the allocation word. -/
theorem split_test {Y S J : Type*} {out : Y → S} {parent child : Y → J}
    (read : S → J → J) {a b : Y} (ha : read (out a) (parent a) = child a)
    (hb : read (out b) (parent b) = child b) (hp : parent a = parent b)
    (hc : child a ≠ child b) : out a ≠ out b := by
  intro h
  rw [← ha,← hb,h,hp] at hc
  exact hc rfl

/-- The prediction obstruction also bounds the tail of every sufficient
window. A measurable completion of the observation suffices. -/
theorem swap_radius (hx : MeasurePreserving x μ ν) (hy : MeasurePreserving y μ ν)
    (hw : Measurable W) (hf : Measurable F) {c : I → X}
    (mc : Measurable c) (hc : ∀ a, W (c (W a)) = W a)
    {bad : Set X} (h : ∀ᵐ a ∂ν, a ∉ bad → ∀ b, W b = W a → F b = F a) :
    μ.real {z | F (x z) ≠ F (y z)} ≤
      μ.real {z | W (x z) ≠ W (y z)} + 2 * ν.real bad := by
  refine (swap_error hx hy hw hf (F ∘ c) (hf.comp mc)).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [h] with a ha he
  by_contra hn
  exact he (ha hn (c (W a)) (hc a))

end Radius
end UniversalPoisson
