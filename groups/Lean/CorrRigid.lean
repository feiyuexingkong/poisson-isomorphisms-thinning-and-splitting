module

public import Correlation

@[expose] public section

/-!
# The equality case in the comparison of orbit correlations
-/

open MeasureTheory Set Function Filter
noncomputable section
namespace PoissonGroups
namespace Observable

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} [IsProbabilityMeasure ν]
    (A : Observable ν) {T L : S → S}

def energy := ∫ x, A.g x * A.g x ∂ν

lemma signed_eq (p : MeasurePreserving L ν ν) (q : MeasurePreserving T ν ν)
    (s : ℝ) (ss : s^2 = 1)
    (h : A.energy ≤ s * ∫ x, A.g (L x) * A.g (T x) ∂ν) :
    ∀ᵐ x ∂ν, A.g (L x) = s * A.g (T x) := by
  let f := A.g ∘ L
  let g := A.g ∘ T
  have mf := A.meas.comp p.measurable
  have mg := A.meas.comp q.measurable
  have iff' : Integrable (fun x => f x * f x) ν :=
    integral_bdd_mul mf (fun _ => A.norm _) mf (fun _ => A.norm _)
  have igg : Integrable (fun x => g x * g x) ν :=
    integral_bdd_mul mg (fun _ => A.norm _) mg (fun _ => A.norm _)
  have ifg : Integrable (fun x => f x * g x) ν :=
    integral_bdd_mul mf (fun _ => A.norm _) mg (fun _ => A.norm _)
  have i1 : Integrable (fun x => f x * f x + g x * g x) ν := iff'.add igg
  have i2 : Integrable (fun x => 2*s * (f x * g x)) ν := ifg.const_mul _
  let v (x : S) := f x * f x + g x * g x - 2*s * (f x * g x)
  have rep (x) : v x = (f x - s * g x)^2 := by
    unfold v
    linear_combination -(g x ^ 2) * ss
  have pos : 0 ≤ v := fun x => by rw [rep]; exact sq_nonneg _
  have le : (∫ x, v x ∂ν) ≤ 0 := by
    have eq1 : ∫ x, f x * f x ∂ν = A.energy :=
      integral_preserved p (A.meas.mul A.meas)
    have eq2 : ∫ x, g x * g x ∂ν = A.energy :=
      integral_preserved q (A.meas.mul A.meas)
    unfold v
    rw [integral_sub i1 i2,integral_add iff' igg,integral_const_mul,eq1,eq2]
    change A.energy ≤ s * ∫ x, f x * g x ∂ν at h
    linarith
  have it : Integrable v ν := i1.sub i2
  filter_upwards [(integral_eq_zero_iff_of_nonneg pos it).mp
    (le.antisymm (integral_nonneg pos))] with x hx
  change v x = 0 at hx
  rw [rep,sq_eq_zero_iff,sub_eq_zero] at hx
  exact hx

theorem corr_rigid (p : MeasurePreserving L ν ν) (q : MeasurePreserving T ν ν)
    (h : A.energy ≤ |∫ x, A.g (L x) * A.g (T x) ∂ν|) :
    T =ᵐ[ν] L := by
  rcases le_abs.mp h with hp|hn
  · filter_upwards [A.signed_eq p q 1 (by norm_num) (by rwa [one_mul])] with x hx
    rw [one_mul] at hx
    exact A.inj hx.symm
  have eq := A.signed_eq p q (-1) (by norm_num) (by rw [neg_one_mul]; exact hn)
  have impossible : ν (L ⁻¹' {x | 1/4 < A.g x}) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [eq] with x hx
    intro z
    change 1/4 < A.g (L x) at z
    linarith [A.lower (T x)]
  rw [p.measure_preimage (measurableSet_lt measurable_const A.meas).nullMeasurableSet] at impossible
  exact (A.upper.ne' impossible).elim

end Observable
end PoissonGroups
