module

public import Correlation

@[expose] public section

/-!
# Recovering powers of correlations from invariant moments
-/

open MeasureTheory Set Function Filter TopologicalSpace IIDCloud
noncomputable section
namespace PoissonGroups
namespace Observable

variable {K S : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [MeasurableSpace K] [BorelSpace K] [CompactSpace K]
    [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S] [SecondCountableTopology S]
    [MulAction K S] [ContinuousSMul K S] {ν : Measure S} [IsProbabilityMeasure ν]
    (A : Observable ν) {T : S → S} {n : ℕ}

def test (T : S → S) (x : Tuple S n) := ∏ i, A.g (T (x i))

omit [TopologicalSpace S] [BorelSpace S] [SecondCountableTopology S] [IsProbabilityMeasure ν] in
lemma test_meas (mt : Measurable T) : Measurable (A.test T (n := n)) :=
  Finset.measurable_prod _ fun i _ => A.meas.comp (mt.comp (measurable_pi_apply i))

omit [TopologicalSpace S] [BorelSpace S] [SecondCountableTopology S] [IsProbabilityMeasure ν] in
lemma test_norm (x : Tuple S n) : ‖A.test T x‖ ≤ 1 := by
  rw [test,norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => A.norm _)

variable (K)

lemma recover (mt : Measurable T) (n : ℕ) :
    ∫ x, A.moment K x * A.test T x ∂iid ν n =
      ∫ k, (A.corr T k)^n ∂average K := by
  have it : Integrable (fun p : Tuple S n × K => A.product p.2 p.1 * A.test T p.1)
      ((iid ν n).prod (average K)) :=
    integral_bdd_mul A.product_meas (fun p => A.product_norm p.2 p.1)
      ((A.test_meas mt).comp measurable_fst) (fun p => A.test_norm _)
  rw [show (∫ x, A.moment K x * A.test T x ∂iid ν n) =
      ∫ x, ∫ k, A.product k x * A.test T x ∂average K ∂iid ν n by
      simp only [moment,integral_mul_const]]
  rw [integral_integral_swap it]
  apply integral_congr_ae
  filter_upwards with k
  simp only [test,product,← Finset.prod_mul_distrib]
  have h := integral_fintype_prod_eq_pow (ι := Fin n) (μ := ν)
    (fun z => A.g (k⁻¹ • z) * A.g (T z))
  rw [Fintype.card_fin] at h
  exact h

theorem same_moments (mp : MeasurePreserving T ν ν)
    (sym : ∀ᵐ x ∂iid ν n, A.moment K (T ∘ x) = A.moment K x) :
    (∫ k, (A.corr id k)^n ∂average K) = ∫ k, (A.corr T k)^n ∂average K := by
  rw [← A.recover K measurable_id,← A.recover K mp.measurable]
  have hm : Measurable (fun x : Tuple S n => A.moment K x * A.test id x) :=
    (A.moment_meas K).mul (A.test_meas measurable_id)
  refine (integral_preserved (tuple_mp mp n) hm).symm.trans (integral_congr_ae ?_)
  filter_upwards [sym] with x hx
  rw [hx]
  rfl

end Observable
end PoissonGroups
