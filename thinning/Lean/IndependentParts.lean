module

public import CloudAvoidance
public import CircleParts

@[expose] public section

/-!
# Disjoint labels carry independent Poisson configurations
-/
open MeasureTheory Set Filter
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Tori
namespace Family
open Cube EquivariantThinning.Ordering IIDCloud

variable {I S : Type*} [Fintype I] [MeasurableSpace S]
variable (F : Family I S)

open scoped ENNReal

variable {a : ℝ}

def input (a : ℝ) (i : I) := process (F.comp i) (pois (a * F.w i))

lemma input_prob [MeasurableEq S] (ha : 0 ≤ a) (i : I) : IsProbabilityMeasure (F.input a i) :=
  process_probability _ (pois_law (mul_nonneg ha (F.pos i).le))

lemma label_measure (A : I → Set S) (h : ∀ i, MeasurableSet (A i)) :
    F.law.real (⋃ i, {x | F.label x = i} ∩ A i) = ∑ i, F.w i * (F.comp i).real (A i) := by
  rw [F.law_real (MeasurableSet.iUnion fun i => (F.fibre i).inter (h i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : (⋃ j, {x | F.label x = j} ∩ A j) =ᵐ[F.comp i] A i := by
    filter_upwards [F.support i] with x hx
    simp [hx]
  rw [measureReal_congr e]

variable [StandardBorelSpace S]

/-- Equality of the full product measures, with no integration over
a latent assignment of ordered labels. -/
theorem independent_parts (ha : 0 ≤ a) :
    (process F.law (pois a)).map F.parts = Measure.pi (F.input a) := by
  have hp := process_probability F.law (pois_law ha)
  have hq := F.input_prob ha
  symm
  refine Measure.pi_eq_generateFrom (C := fun _ => avoidClass S)
    (fun _ => generated.symm) (fun _ => avoid_pi) ?_ ?_
  · intro i
    exact ⟨fun _ => univ,fun _ => ⟨∅,MeasurableSet.empty,avoid_empty.symm⟩,
      fun _ => measure_lt_top _ _,Set.eq_univ_of_forall fun x => mem_iUnion.mpr ⟨0,mem_univ x⟩⟩
  intro T hT
  change ∀ i, ∃ V : Set S, MeasurableSet V ∧ T i = avoid V at hT
  choose V hV he using hT
  have eq : F.parts ⁻¹' univ.pi T = avoid (⋃ i, {x | F.label x = i} ∩ V i) := by
    ext X
    rw [show T = fun i => avoid (V i) from funext he]
    simp only [mem_preimage,mem_univ_pi,avoid,mem_ofPred_eq,F.mem_parts,mem_iUnion,mem_inter_iff]
    grind
  have q (i) : F.input a i (T i) = ENNReal.ofReal (Real.exp (-(a * (F.w i *
      (F.comp i).real (V i))))) := by
    rw [he i,input,process_avoid (mul_nonneg ha (F.pos i).le) (hV i),mul_assoc]
  rw [Measure.map_apply F.parts_meas
    (MeasurableSet.univ_pi fun i => by rw [he i]; exact avoid_meas (hV i)),eq,
    process_avoid ha (MeasurableSet.iUnion fun i => (F.fibre i).inter (hV i)),
    F.label_measure V hV,Finset.mul_sum,← Finset.sum_neg_distrib]
  simp_rw [q]
  have step (s : Finset I) :
      ENNReal.ofReal (Real.exp (∑ i ∈ s, -(a * (F.w i * (F.comp i).real (V i))))) =
      ∏ i ∈ s, ENNReal.ofReal (Real.exp (-(a * (F.w i * (F.comp i).real (V i))))) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi,Finset.prod_insert hi,Real.exp_add,
        ENNReal.ofReal_mul (Real.exp_pos _).le,ih]
  exact step _

end Family
end Tori
end EquivariantThinning
