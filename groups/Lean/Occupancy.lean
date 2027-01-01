module

public import Portion

@[expose] public section

/-!
# Exponential moments for occupation of the base sites

The event tested below may depend arbitrarily on the whole input.
A tangent inequality for the exponential gives a uniform positive
lower bound on the conditional occupied fraction, at every level.
-/

open MeasureTheory MeasurableSpace Set Filter Function TopologicalSpace IIDCloud
open UniversalPoisson.Codes FinitePoissonSplitting
open scoped ENNReal Pointwise

noncomputable section
namespace PoissonGroups

namespace Occupancy

structure Tilt (a b : ℝ) where
  d : ℝ
  t : ℝ
  pd : 0 < d
  pt : 0 < t
  gap : Real.exp (-a) * Real.exp d + Real.exp (d-t) ≤ Real.exp (-b)

def tilt {a b : ℝ} (h : b < a) : Tilt a b := by
  let d := (a-b)/2
  let u := Real.exp (-b) - Real.exp (-a) * Real.exp d
  have hu : 0 < u := by
    unfold u
    rw [← Real.exp_add,sub_pos]
    apply Real.exp_lt_exp.mpr
    unfold d
    linarith
  let t := max 1 (d - Real.log u)
  refine ⟨d,t,by unfold d; linarith,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  have le : d-t ≤ Real.log u := by linarith [show d-Real.log u ≤ t from le_max_right _ _]
  have e := Real.exp_le_exp.mpr le
  rw [Real.exp_log hu] at e
  unfold u at e
  linarith

variable {a b : ℝ} (r : Tilt a b) {S : Type*}

open scoped Classical in
def logWeight (Y : Cloud S) := if Y = ∅ then r.d else r.d - r.t

def weight (Y : Cloud S) := Real.exp (logWeight r Y)

lemma weight_le (Y : Cloud S) : weight r Y ≤ Real.exp r.d := by
  classical
  apply Real.exp_le_exp.mpr
  unfold logWeight
  split <;> linarith [r.pt]

lemma weight_pos (Y : Cloud S) : 0 < weight r Y := Real.exp_pos _

variable [MeasurableSpace S] [StandardBorelSpace S]

lemma weight_meas : Measurable (weight r (S := S)) := by
  classical
  exact Real.measurable_exp.comp (Measurable.ite (measurableSet_singleton _)
    measurable_const measurable_const)

lemma moment (κ : Measure (Cloud S)) [IsProbabilityMeasure κ]
    (h : κ.real {∅} = Real.exp (-a)) :
    ∫ Y, weight r Y ∂κ ≤ Real.exp (-b) := by
  classical
  let E := ({∅} : Set (Cloud S))
  have me : MeasurableSet E := measurableSet_singleton _
  have ie := (integrable_const (μ := κ) (Real.exp r.d)).indicator me
  have it := integrable_const (μ := κ) (Real.exp (r.d-r.t))
  have z : Integrable (weight r) κ := Integrable.of_bound
    (weight_meas r).aestronglyMeasurable (Real.exp r.d)
    (ae_of_all _ fun Y => by rw [Real.norm_of_nonneg (weight_pos r Y).le]; exact weight_le _ _)
  refine (integral_mono z (ie.add it) ?_).trans ?_
  · intro Y
    change weight r Y ≤ E.indicator (fun _ => Real.exp r.d) Y + Real.exp (r.d-r.t)
    by_cases e : Y = ∅
    · rw [indicator_of_mem (show Y ∈ E from e)]
      exact (weight_le _ _).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
    rw [indicator_of_notMem (show Y ∉ E from e),zero_add,weight,logWeight,ite_eq_right e]
  simp only [Pi.add_apply]
  rw [integral_add ie it,integral_indicator_const _ me,integral_const,probReal_univ,
    one_smul,smul_eq_mul,show κ.real E = _ from h]
  exact r.gap

variable {I Ω : Type*} [Fintype I] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {κ : Measure (Cloud S)} [IsProbabilityMeasure κ] {X : Ω → I → Cloud S}

def product (Y : I → Cloud S) := ∏ i, weight r (Y i)

lemma product_meas : Measurable (product r (I := I) (S := S)) :=
  Finset.measurable_prod _ fun i _ => (weight_meas r).comp (measurable_pi_apply i)

lemma product_int (p : Measurable X) :
    Integrable (fun w => product r (X w)) μ := by
  refine Integrable.of_bound ((product_meas r).comp p).aestronglyMeasurable
    ((Real.exp r.d) ^ Fintype.card I) (ae_of_all _ fun w => ?_)
  have h : 0 ≤ product r (X w) := Finset.prod_nonneg fun i _ => (weight_pos r (X w i)).le
  rw [Real.norm_of_nonneg h,← Finset.card_univ,← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => (weight_pos r _).le) fun _ _ => weight_le r _

omit [IsProbabilityMeasure μ] in
lemma product_moment (p : MeasurePreserving X μ (Measure.pi fun _ => κ))
    (h : κ.real {∅} = Real.exp (-a)) :
    ∫ w, product r (X w) ∂μ ≤ Real.exp (-b * Fintype.card I) := by
  rw [← integral_map p.measurable.aemeasurable (product_meas r).aestronglyMeasurable,
    p.map_eq]
  unfold product
  rw [integral_fintype_prod_eq_pow (weight r),mul_comm,Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (integral_nonneg fun _ => (weight_pos _ _).le) (moment r κ h) _

end Occupancy
end PoissonGroups
