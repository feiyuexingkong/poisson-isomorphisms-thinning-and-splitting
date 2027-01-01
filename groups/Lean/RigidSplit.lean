module

public import MomentTest
public import ExtremeMoment
public import CorrRigid

@[expose] public section

/-!
# Exact symmetry in one compact block

The split identifies a canonical statistic of every sufficiently high
order. The comparison of high moments shows that any additional symmetry
must agree with the action of one group element almost surely.
-/

open MeasureTheory Set Function Filter TopologicalSpace IIDCloud
open FinitePoissonSplitting
noncomputable section
namespace PoissonGroups

variable {K S : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [MeasurableSpace K] [BorelSpace K] [CompactSpace K]
    [TopologicalSpace S] [CompactSpace S] [T2Space S] [MeasurableSpace S]
    [BorelSpace S] [SecondCountableTopology S] [StandardBorelSpace S]
    [MulAction K S] [ContinuousSMul K S] {ν : Measure S} [IsProbabilityMeasure ν]
    [ν.WeaklyRegular] [NullSingletonClass ν]
    {a b : ℝ} {m : ℕ}

omit [NullSingletonClass ν] [StandardBorelSpace S] in
theorem Observable.rigid (A : Observable ν)
    (pres : ∀ k : K, MeasurePreserving (fun x : S => k • x) ν ν)
    {T : S → S} (mp : MeasurePreserving T ν ν) (r : ℝ)
    (e : ∀ n : ℕ, r < n → ∀ᵐ x ∂iid ν n, A.moment K (T ∘ x) = A.moment K x) :
    ∃ k : K, T =ᵐ[ν] fun x => k • x := by
  have h := A.continuous_corr K pres measurable_id
  have h' := A.continuous_corr K pres mp.measurable
  obtain ⟨k,hk⟩ := max_of_moments h h' (r := r)
    (fun i hi => A.same_moments K mp (e i hi)) (1 : K)
  have en : A.corr id (1 : K) = A.energy := by simp [Observable.corr,Observable.energy]
  rw [en] at hk
  exact ⟨k⁻¹,A.corr_rigid (pres k⁻¹) mp hk⟩

def Detects (ν : Measure S) (J : Set (S ≃ᵐ S)) (r : ℝ) (F : Cloud S → Cloud S) : Prop :=
  ∀ T : S → S, MeasurePreserving T ν ν →
    (∀ᵐ c ∂process ν r, F (pushed T c) = pushed T (F c)) →
    ∃ g ∈ J, T =ᵐ[ν] g

theorem rigid_split (ν : Measure S) [IsProbabilityMeasure ν] [ν.WeaklyRegular]
    [NullSingletonClass ν] (K : Type*) [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [MeasurableSpace K] [BorelSpace K] [CompactSpace K] [MulAction K S] [ContinuousSMul K S]
    (hK : ∀ g ∈ actions K S, MeasurePreserving g ν ν)
    (codes : ∀ n, m < n → Nonempty (OrderCode ν (actions K S) n))
    (h : Adequate a b m) :
    ∃ F P, BlockSplit ν (actions K S) a b m F P ∧ Detects ν (actions K S) (a+b) F := by
  obtain ⟨A⟩ := Observable.exists_observable ν
  have pres (k : K) : MeasurePreserving (fun x : S => k • x) ν ν := hK _ ⟨k,rfl⟩
  obtain ⟨j,hj⟩ := exists_nat_gt b
  let R : Signal a b m := ⟨h,j,hj⟩
  obtain ⟨F,P,s,det⟩ := R.split (A.signature K pres) hK codes
  refine ⟨F,P,s,?_⟩
  intro T mp eq
  suffices ∃ k : K, T =ᵐ[ν] fun x => k • x by
    obtain ⟨k,hk⟩ := this
    exact ⟨_,⟨k,rfl⟩,hk⟩
  apply A.rigid pres mp a
  intro n hn
  have lt : 1 < n := by
    have p : (1:ℝ) < n := by linarith [h.cmin]
    exact_mod_cast p
  filter_upwards [det.detect s.left mp eq hn (A.signature_symm K pres lt)] with x hx
  rw [A.signature_value K pres lt,A.signature_value K pres lt] at hx
  linarith

end PoissonGroups
