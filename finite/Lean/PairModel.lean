module

public import PairIntegral

@[expose] public section

/-! # The two-input-size model and total variation -/
open MeasureTheory Set Filter Function IIDCloud PoissonGroups EquivariantThinning.Cube
open UniversalPoisson.Codes
noncomputable section
namespace FinitePoissonSplitting
namespace Pairs
open Roles Trial



open scoped ENNReal

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} {p : ℝ}
    {F G : Cloud S → Cloud S} {U : Set (Cloud S)}

def blend (ν : Measure S) (a b : ℕ) (p : ℝ) :=
  ENNReal.ofReal p • positions ν a + ENNReal.ofReal (1-p) • positions ν b

def input (ν : Measure S) (p : ℝ) := blend ν 2 3 p
def targetA (ν : Measure S) (p : ℝ) := blend ν 2 1 p
def targetB (ν : Measure S) (p : ℝ) := blend ν 0 1 (2*p-1)

def rho (p : ℝ) := (2*p-1)/p
def loss (p : ℝ) := (1-p)*rho p*(2*rho p-1)

def exactSplit (ν : Measure S) (p : ℝ) : Prop :=
  ∃ F G, Partitions F G ∧ (input ν p).map F = targetA ν p ∧ (input ν p).map G = targetB ν p

def CountLaw (μ η : Measure (Cloud S)) :=
  ∀ i, μ.real (sizeSet S i) = η.real (sizeSet S i)

structure CountSplit (ν : Measure S) (p : ℝ) (F G : Cloud S → Cloud S) : Prop
    extends Partitions F G where
  first : CountLaw ((input ν p).map F) (targetA ν p)
  second : CountLaw ((input ν p).map G) (targetB ν p)

def tv (μ η : Measure (Cloud S)) :=
  sSup {v : ℝ | ∃ U, MeasurableSet U ∧ |μ.real U - η.real U| = v}

lemma tv_ge (μ η : Measure (Cloud S)) [IsProbabilityMeasure μ] [IsProbabilityMeasure η]
    (hu : MeasurableSet U) : μ.real U - η.real U ≤ tv μ η := by
  refine (le_abs_self _).trans (le_csSup ?_ ⟨U,hu,rfl⟩)
  refine ⟨1,?_⟩
  rintro _ ⟨D,_,rfl⟩
  rw [abs_le]
  constructor <;> linarith [measureReal_nonneg (μ := μ) (s := D),
    measureReal_nonneg (μ := η) (s := D),measureReal_le_one (μ := μ) (s := D),
    measureReal_le_one (μ := η) (s := D)]

lemma tv_le {μ η : Measure (Cloud S)} {r : ℝ}
    (h : ∀ U, MeasurableSet U → |μ.real U - η.real U| ≤ r) : tv μ η ≤ r := by
  refine csSup_le ⟨_,∅,MeasurableSet.empty,rfl⟩ ?_
  rintro _ ⟨D,m,rfl⟩
  exact h D m

lemma tv_same (μ : Measure (Cloud S)) : tv μ μ ≤ 0 := tv_le (by simp)

structure Range (p : ℝ) : Prop where
  low : 1/2 ≤ p
  high : p < 1

lemma Range.pos (h : Range p) : 0 < p := by linarith [h.low]
lemma Range.blo (h : Range p) : 0 ≤ 2*p-1 := by linarith [h.low]
lemma Range.bhi (h : Range p) : 2*p-1 ≤ 1 := by linarith [h.high]

def chanceOf (ν : Measure S) (F : Cloud S → Cloud S) (U : Set (Cloud S)) (n : ℕ) :=
  ∫ z, hit U (F (sample z)) ∂iid ν n

variable [MeasurableEq S] [IsProbabilityMeasure ν]

lemma blend_real (ν : Measure S) [IsProbabilityMeasure ν] {a b : ℕ}
    (hp : 0 ≤ p) (hq : p ≤ 1) (hu : MeasurableSet U) :
    (blend ν a b p).real U = p * base ν U a + (1-p) * base ν U b := by
  have e (i) : (positions ν i).real U = base ν U i := by
    rw [base_event hu,measureReal_def,measureReal_def,positions,Measure.map_apply measurable_sample hu]
  rw [← e,← e]
  simp only [measureReal_def,blend]
  rw [add_apply,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))]
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal hp,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hq)]

lemma blend_probability (ν : Measure S) [IsProbabilityMeasure ν] (a b : ℕ)
    (hp : 0 ≤ p) (hq : p ≤ 1) : IsProbabilityMeasure (blend ν a b p) where
  measure_univ := by
    rw [blend,add_apply,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,
      measure_univ,measure_univ,mul_one,mul_one,← ENNReal.ofReal_add hp (sub_nonneg.mpr hq),
      add_sub_cancel,ENNReal.ofReal_one]

lemma Range.input_prob (h : Range p) (ν : Measure S) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (input ν p) := blend_probability ν _ _ h.pos.le h.high.le

lemma Range.target_prob (h : Range p) (ν : Measure S) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (targetA ν p) := blend_probability ν _ _ h.pos.le h.high.le

lemma input_real (h : Range p) (mf : Measurable F) (hu : MeasurableSet U) :
    ((input ν p).map F).real U = p * chanceOf ν F U 2 + (1-p) * chanceOf ν F U 3 := by
  rw [measureReal_def,Measure.map_apply mf hu]
  exact blend_real ν h.pos.le h.high.le (mf hu)

lemma input_eq (h : Range p) (mf : Measurable F) (η : Measure (Cloud S))
    [IsProbabilityMeasure η]
    (e : ∀ U, MeasurableSet U → p * chanceOf ν F U 2 + (1-p) * chanceOf ν F U 3 = η.real U) :
    (input ν p).map F = η := by
  have := h.input_prob ν
  have : IsProbabilityMeasure ((input ν p).map F) :=
    (Measure.isProbabilityMeasure_map_iff mf.aemeasurable).mpr (h.input_prob ν)
  ext U hU
  have a := congrArg ENNReal.ofReal ((input_real h mf hU).trans (e U hU))
  simpa only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] using a

variable [NullSingletonClass ν]

lemma blend_count (ν : Measure S) [IsProbabilityMeasure ν] [NullSingletonClass ν] {a b : ℕ}
    (hp : 0 ≤ p) (hq : p ≤ 1) (i : ℕ) :
    (blend ν a b p).real (sizeSet S i) =
      p * (if a = i then 1 else 0) + (1-p) * (if b = i then 1 else 0) := by
  rw [blend_real ν hp hq (size_meas S i),base_size,base_size]

end Pairs
end FinitePoissonSplitting
