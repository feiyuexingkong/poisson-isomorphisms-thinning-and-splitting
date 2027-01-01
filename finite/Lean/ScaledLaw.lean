module

public import AwayTable

@[expose] public section

/-! # Normalizing all three count measures with a common scalar -/
open MeasureTheory Set Filter Function Real PoissonGroups
open scoped Topology
noncomputable section
namespace FinitePoissonSplitting
namespace Completion


open Roles IIDCloud

variable {S : Type*} [MeasurableSpace S] (ν : Measure S)
    {a b : ℝ} {t : Table} {F G : Cloud S → Cloud S}

lemma normalize {w : ℕ → ℝ} (h : ∀ i, exp (-b) * w i = mass a i) :
    ENNReal.ofReal (exp (-b)) • mixture ν w = process ν a := by
  ext U hu
  rw [smul_apply,smul_eq_mul,mixture,process,Measure.sum_apply _ hu,
    Measure.sum_apply _ hu,← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro n
  rw [smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,← mul_assoc,
    ← ENNReal.ofReal_mul (exp_pos _).le,h,mass_eq]
  rfl

lemma normalize_input (c : ℝ) :
    ENNReal.ofReal (exp (-c)) • mixture ν (expTerm c) = process ν c :=
  normalize ν fun i => (mass_eq c i).symm

lemma normalize_target (a b : ℝ) :
    ENNReal.ofReal (exp (-(a+b))) • mixture ν (target a b) = process ν a := by
  apply normalize
  intro i
  rw [target,← mul_assoc,← exp_add,show -(a+b)+b = -a by ring,mass_eq]

lemma scaled_maps (ha : 0 < a) (hb : 0 < b)
    (h : Realizes ν (expTerm (a+b)) (target a b) (target b a) t F G) :
    Admits ν a b := by
  refine ⟨ha,hb,F,G,h.toPartitions,?_,?_⟩
  · rw [← normalize_input ν (a+b),Measure.map_smul _ h.left.aemeasurable,h.first,normalize_target]
  · rw [← normalize_input ν (a+b),Measure.map_smul _ h.right.aemeasurable,h.second,
      add_comm a b,normalize_target]

end Completion
end FinitePoissonSplitting
