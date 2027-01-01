module

public import SphereCriteria
public import Mathlib.Analysis.Normed.Group.Quotient

@[expose] public section

/-!
# Uniform ball volumes determine the probability measure

On a compact metric group with translation-invariant metric an
isometry preserves normalized Haar measure. The proof uses product
measure on pairs of nearby points and regularity.
-/
open MeasureTheory Set Filter Metric
open scoped ENNReal
noncomputable section
namespace EquivariantThinning
namespace Flat

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable {μ η : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure η]

def nearSet (K : Set X) (r : ℝ) := {p : X × X | p.1 ∈ K ∧ dist p.2 p.1 < r}

lemma near_meas {K : Set X} (m : MeasurableSet K) (r : ℝ) : MeasurableSet (nearSet K r) :=
  (m.preimage measurable_fst).inter
    (measurableSet_lt (measurable_snd.dist measurable_fst) measurable_const)

omit [IsProbabilityMeasure μ] in
lemma near_mass {K : Set X} (m : MeasurableSet K) {r : ℝ} {v : ℝ≥0∞}
    (h : ∀ x, η (ball x r) = v) :
    (μ.prod η) (nearSet K r) = v * μ K := by
  rw [Measure.prod_apply (near_meas m r)]
  have eq : (fun x => η (Prod.mk x ⁻¹' nearSet K r)) = K.indicator (fun _ => v) := by
    funext x
    by_cases a : x ∈ K
    · have e : Prod.mk x ⁻¹' nearSet K r = ball x r := by ext; simp [nearSet,a]
      rw [e,h,Set.indicator_of_mem a]
    · have e : Prod.mk x ⁻¹' nearSet K r = ∅ := by ext; simp [nearSet,a]
      rw [e,measure_empty,Set.indicator_of_notMem a]
  rw [eq,lintegral_indicator m,setLIntegral_const]

lemma balls_le {V : ℝ → ℝ≥0∞} (a : ∀ r, 0 < r → ∀ x, μ (ball x r) = V r)
    (b : ∀ r, 0 < r → ∀ x, η (ball x r) = V r)
    (pos : ∀ r, 0 < r → V r ≠ 0) (fin : ∀ r, 0 < r → V r ≠ ⊤)
    (U : Set X) (hu : IsOpen U) : μ U ≤ η U := by
  rw [hu.measure_eq_iSup_isCompact μ]
  refine iSup_le fun K => iSup_le fun sub => iSup_le fun compact => ?_
  obtain ⟨r,hr,inc⟩ := compact.exists_thickening_subset_open hu sub
  have incl : nearSet K r ⊆ Prod.swap ⁻¹' nearSet U r := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    exact ⟨inc (mem_thickening_iff.mpr ⟨x,hx,hy⟩),(dist_comm x y).trans_lt hy⟩
  have mp : MeasurePreserving Prod.swap (μ.prod η) (η.prod μ) :=
    Measure.measurePreserving_swap
  have e := measure_mono (μ := μ.prod η) incl
  rw [mp.measure_preimage (near_meas hu.measurableSet r).nullMeasurableSet,
    near_mass compact.measurableSet (b r hr),near_mass hu.measurableSet (a r hr)] at e
  exact (ENNReal.mul_le_mul_iff_right (pos r hr) (fin r hr)).mp e

theorem balls_determine {V : ℝ → ℝ≥0∞} (a : ∀ r, 0 < r → ∀ x, μ (ball x r) = V r)
    (b : ∀ r, 0 < r → ∀ x, η (ball x r) = V r)
    (pos : ∀ r, 0 < r → V r ≠ 0) (fin : ∀ r, 0 < r → V r ≠ ⊤) : μ = η :=
  Measure.OuterRegular.ext_isOpen fun U h =>
    le_antisymm (balls_le a b pos fin U h) (balls_le b a pos fin U h)

variable {M : Type*} [NormedAddCommGroup M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
variable {ν : Measure M} [IsProbabilityMeasure ν] [Measure.IsAddHaarMeasure ν]

omit [CompactSpace M] in
lemma ball_translate (ν : Measure M) [Measure.IsAddHaarMeasure ν]
    (x : M) (r : ℝ) : ν (ball x r) = ν (ball 0 r) := by
  have eq : (fun y : M => x + y) ⁻¹' ball x r = ball 0 r := by
    ext y
    simp [dist_eq_norm]
  exact (measure_preimage_add ν x (ball x r)).symm.trans (congrArg ν eq)

def isometries (M : Type*) [MetricSpace M] [MeasurableSpace M] :=
  {g : M ≃ᵐ M | Isometry g}

theorem iso_preserving (ν : Measure M) [IsProbabilityMeasure ν] [Measure.IsAddHaarMeasure ν] :
    ∀ g ∈ isometries M, MeasurePreserving g ν ν := by
  intro g hg
  have iso : Isometry g := hg
  have prob : IsProbabilityMeasure (ν.map g) :=
    (Measure.isProbabilityMeasure_map_iff g.measurable.aemeasurable).mpr inferInstance
  refine ⟨g.measurable,balls_determine (V := fun r => ν (ball 0 r)) ?_
    (fun r _ x => ball_translate ν x r) (fun _ hr => (measure_ball_pos ν 0 hr).ne')
    (fun _ _ => measure_ne_top _ _)⟩
  intro r _ x
  have e : g ⁻¹' ball x r = ball (g.symm x) r := by
    ext y
    have a := iso.dist_eq y (g.symm x)
    rw [g.apply_symm_apply] at a
    simp only [mem_preimage,mem_ball,a]
  rw [Measure.map_apply g.measurable measurableSet_ball,e,ball_translate]

end Flat
end EquivariantThinning
