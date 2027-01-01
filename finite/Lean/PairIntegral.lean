module

public import TrialJoint

@[expose] public section

/-! # Ordered pair and triple integral formulas -/
open MeasureTheory Set Filter Function IIDCloud PoissonGroups EquivariantThinning.Cube
open UniversalPoisson.Codes
noncomputable section
namespace FinitePoissonSplitting
namespace Pairs
open Roles Trial



variable {S : Type*} [MeasurableSpace S] {ν : Measure S} [IsProbabilityMeasure ν]

lemma two {F : Tuple S 2 → ℝ} (h : Integrable F (iid ν 2)) :
    (∫ x, F x ∂iid ν 2) = ∫ x, ∫ y, F ![x,y] ∂ν ∂ν := by
  have u := (measurePreserving_finTwoArrow ν).symm
  refine (u.integral_comp' F).symm.trans ?_
  exact integral_prod _ (u.integrable_comp_of_integrable h)

lemma three {F : Tuple S 3 → ℝ} (h : Integrable F (iid ν 3)) :
    (∫ x, F x ∂iid ν 3) =
      ∫ v, ∫ z, F ![v 0,v 1,z] ∂ν ∂iid ν 2 := by
  let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => S) (Fin.last 2)
  have mp : MeasurePreserving E (iid ν 3) (ν.prod (iid ν 2)) :=
    measurePreserving_piFinSuccAbove (fun _ => ν) (Fin.last 2)
  have e (z : S) (v : Tuple S 2) : E.symm (z,v) = ![v 0,v 1,z] := by
    apply E.injective
    rw [E.apply_symm_apply]
    apply Prod.ext
    · rfl
    · funext i
      fin_cases i <;> rfl
  refine (mp.symm.integral_comp' F).symm.trans ?_
  refine (integral_prod_symm _ (mp.symm.integrable_comp_of_integrable h)).trans ?_
  simp only [comp_apply,e]

lemma xy (ν : Measure S) [IsProbabilityMeasure ν] {f : S → ℝ} (mf : Measurable f) :
    (∫ z, f (z 0) ∂iid ν 2) = ∫ x, f x ∂ν :=
  pull (measurePreserving_eval (fun _ => ν) (0 : Fin 2)) mf

lemma xy_pair {f : S → S → ℝ} (hf : Measurable (uncurry f)) :
    (∫ z, f (z 0) (z 1) ∂iid ν 3) = ∫ z, f (z 0) (z 1) ∂iid ν 2 := by
  have a := pull (mp_pair (n := 3) ν (i := 0) (j := 1) (by decide)) hf
  have b := pull (measurePreserving_finTwoArrow ν) hf
  exact a.trans b.symm

lemma one_edge {X : Type*} [MeasurableSpace X] {f g : X → S} (mf : Measurable f)
    (mg : Measurable g) : Measurable (fun x => ![f x,g x]) := by
  apply Measurable.of_eval
  intro i
  fin_cases i
  · exact mf
  · exact mg

lemma one_vertex {X : Type*} [MeasurableSpace X] {f : X → S} (mf : Measurable f) :
    Measurable (fun x => ![f x]) := by
  apply Measurable.of_eval
  intro i
  fin_cases i
  exact mf

omit [MeasurableSpace S]

lemma two_eta (z : Tuple S 2) : ![z 0,z 1] = z := by funext i; fin_cases i <;> rfl

lemma three_eta (z : Tuple S 3) : ![z 0,z 1,z 2] = z := by funext i; fin_cases i <;> rfl

lemma rev2 (x y : S) : sample ![x,y] = sample ![y,x] := by
  have h : perm (Equiv.swap (0:Fin 2) 1) ![y,x] = ![x,y] := by
    funext i
    fin_cases i <;> rfl
  exact h ▸ sample_perm (Equiv.swap (0:Fin 2) 1) ![y,x]

end Pairs
end FinitePoissonSplitting
