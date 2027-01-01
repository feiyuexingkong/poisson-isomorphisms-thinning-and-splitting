module

public import Observable
public import Detection
public import Mathlib.MeasureTheory.Measure.Haar.Basic

@[expose] public section

/-!
# Averaged products of the centered observable

Integrate the tensor powers of one observable along the action of the
compact group. Invariance follows from Haar invariance. Centering each
coordinate independently gives all the deletion identities.
-/

open MeasureTheory Set Function Filter TopologicalSpace IIDCloud EquivariantThinning.Cube
open scoped ENNReal
noncomputable section
namespace PoissonGroups

variable {K S : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [MeasurableSpace K] [BorelSpace K] [CompactSpace K]

def all_compact (K : Type*) [Group K] [TopologicalSpace K] [CompactSpace K] :
    PositiveCompacts K :=
  ⟨⟨univ,isCompact_univ⟩,by change (interior (univ : Set K)).Nonempty; simp⟩

def average (K : Type*) [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [MeasurableSpace K] [BorelSpace K] [CompactSpace K] : Measure K :=
  Measure.haarMeasure (all_compact K)

instance : IsProbabilityMeasure (average K) where
  measure_univ := Measure.haarMeasure_self (K₀ := all_compact K)

instance : (average K).IsHaarMeasure := by
  unfold average
  infer_instance

def actions (K S : Type*) [Group K] [MeasurableSpace S]
    [MulAction K S] [MeasurableConstSMul K S] : Set (S ≃ᵐ S) :=
  range (fun k : K => MeasurableEquiv.smul k)

namespace Observable

variable [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S] [SecondCountableTopology S]
  [MulAction K S] [ContinuousSMul K S] {ν : Measure S} {n : ℕ} (A : Observable ν)

def product (k : K) (x : Tuple S n) := ∏ i, A.g (k⁻¹ • x i)

def moment (K : Type*) [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [MeasurableSpace K] [BorelSpace K] [CompactSpace K] [MulAction K S] (x : Tuple S n) :=
  ∫ k : K, A.product k x ∂average K

omit [TopologicalSpace K] [IsTopologicalGroup K] [MeasurableSpace K] [BorelSpace K] [CompactSpace K]
  [TopologicalSpace S] [BorelSpace S] [SecondCountableTopology S] [ContinuousSMul K S] in
lemma product_norm (k : K) (x : Tuple S n) : ‖A.product k x‖ ≤ 1 := by
  rw [product,norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => A.norm _)

omit [CompactSpace K] in
lemma product_meas :
    Measurable (fun p : Tuple S n × K => A.product p.2 p.1) := by
  apply Finset.measurable_prod
  intro i _
  exact A.meas.comp (measurable_snd.inv.smul ((measurable_pi_apply i).comp measurable_fst))

variable (K)
lemma moment_meas : Measurable (A.moment K (n := n)) :=
  A.product_meas.stronglyMeasurable.integral_prod_right'.measurable

lemma moment_norm (x : Tuple S n) : ‖A.moment K x‖ ≤ 1 := by
  have m : Measurable (fun k : K => A.product k x) :=
    A.product_meas.comp measurable_prodMk_left
  have it := EquivariantThinning.Boxes.int_bdd (μ := average K) m (fun k => A.product_norm k _)
  exact (norm_integral_le_integral_norm _).trans
    ((integral_mono it.norm (integrable_const 1) (fun k => A.product_norm k _)).trans (by simp))

lemma moment_stable : Invariant (actions K S) (A.moment K (n := n)) := by
  rintro _ ⟨g,rfl⟩ x
  let y := (MeasurableEquiv.smul g) ∘ x
  have hm : Measurable (fun k : K => A.product k y) :=
    A.product_meas.comp measurable_prodMk_left
  change A.moment K y = _
  rw [moment,← integral_preserved (measurePreserving_mul_left (average K) g) hm]
  apply integral_congr_ae
  filter_upwards with k
  apply Finset.prod_congr rfl
  intro i _
  change A.g ((g*k)⁻¹ • g • x i) = _
  rw [mul_inv_rev,mul_smul,inv_smul_smul]

omit [TopologicalSpace S] [BorelSpace S] [SecondCountableTopology S] [ContinuousSMul K S] in
lemma moment_symm (π : Perm n) (x : Tuple S n) :
    A.moment K (perm π x) = A.moment K x := by
  apply integral_congr_ae
  filter_upwards with k
  exact Equiv.prod_comp π (fun i => A.g (k⁻¹ • x i))

variable [IsProbabilityMeasure ν] (pres : ∀ k : K, MeasurePreserving (fun x : S => k • x) ν ν)

include pres in
omit [TopologicalSpace K] [IsTopologicalGroup K] [MeasurableSpace K] [BorelSpace K] [CompactSpace K]
  [TopologicalSpace S] [BorelSpace S] [SecondCountableTopology S] [ContinuousSMul K S] in
lemma prod_fresh (k : K) (i : Fin n) (x : Tuple S n) :
    freshMean ν (A.product k) i x = 0 := by
  let b := ∏ j ∈ Finset.univ.erase i, A.g (k⁻¹ • x j)
  have e (y : Tuple S n) : A.product k (firstFresh i (x,y)) = b * A.g (k⁻¹ • y i) := by
    rw [product,← Finset.prod_erase_mul _ _ (Finset.mem_univ i),fresh_eq]
    apply congrArg (· * A.g (k⁻¹ • y i))
    exact Finset.prod_congr rfl fun j hj => by rw [fresh_neq (Finset.mem_erase.mp hj).1]
  have mp := (pres k⁻¹).comp (measurePreserving_eval (fun _ : Fin n => ν) i)
  have z : ∫ y, A.g (k⁻¹ • y i) ∂iid ν n = 0 :=
    (integral_preserved mp A.meas).trans A.center
  simp only [freshMean,e,integral_const_mul,z,mul_zero]

include pres in
lemma moment_static {f : Tuple S n → ℝ} (hf : f ∈ Tests (Fin n) S) :
    ∫ x, A.moment K x * f x ∂iid ν n = 0 := by
  obtain ⟨mf,bf,i,hf'⟩ := hf
  have it : Integrable (fun p : Tuple S n × K => A.product p.2 p.1 * f p.1)
      ((iid ν n).prod (average K)) :=
    integral_bdd_mul A.product_meas (fun p => A.product_norm p.2 p.1)
      (mf.comp measurable_fst) (fun p => bf _)
  rw [show (∫ x, A.moment K x * f x ∂iid ν n) =
      ∫ x, ∫ k, A.product k x * f x ∂average K ∂iid ν n by
      simp only [moment,integral_mul_const]]
  rw [integral_integral_swap it]
  apply integral_eq_zero_of_ae
  filter_upwards with k
  have m : Measurable (A.product k (n := n)) :=
    A.product_meas.comp measurable_prodMk_right
  rw [freshMean_integral m (A.product_norm k) mf bf hf']
  simp [A.prod_fresh K pres]

def signature (hpres : ∀ k : K, MeasurePreserving (fun x : S => k • x) ν ν) (i : ℕ) : Correction ν (actions K S) i := by
  by_cases h : i ≤ 1
  · exact Correction.zero _ _ _
  refine ⟨fun x => A.moment K x / 4,(A.moment_meas K).div_const _,
    fun g hg x => congrArg (· / (4:ℝ)) (A.moment_stable K g hg x),?_,?_,fun h' => (h h').elim,?_⟩
  · intro x
    rw [norm_div,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
    linarith [A.moment_norm K x]
  · intro x y
    have hx := abs_le.mp (show |A.moment K x| ≤ 1 from A.moment_norm K x)
    have hy := abs_le.mp (show |A.moment K y| ≤ 1 from A.moment_norm K y)
    linarith
  · intro f hf
    simp only [div_mul_eq_mul_div,integral_div,A.moment_static K hpres hf,zero_div]

include pres in
lemma signature_value (hn : 1 < n) (x : Tuple S n) :
    (A.signature K pres n).v x = A.moment K x / 4 := by
  simp [signature,hn.not_ge]

include pres in
lemma signature_symm (hn : 1 < n) : (A.signature K pres n).Symmetric := by
  intro π x
  rw [A.signature_value K pres hn,A.signature_value K pres hn,A.moment_symm K π x]

end Observable
end PoissonGroups
