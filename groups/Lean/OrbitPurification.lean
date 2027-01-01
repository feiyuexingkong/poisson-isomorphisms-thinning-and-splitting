module

public import OrderChart

@[expose] public section

/-!
# Extending invariant decisions to unordered samples

For a label `j` and an ordered sample `x`, the original weight of the
assignment `(j,π)` is `p j (perm π x)`. After purification each assignment
has exactly the same integral against every deletion test. Relabeling
the sample changes only the permutation part of the assignment.
-/

open MeasureTheory Set Filter Function IIDCloud EquivariantThinning.Cube
noncomputable section
namespace PoissonGroups

variable {S J : Type*} [MeasurableSpace S] {n : ℕ} {ν : Measure S}
  {G : Set (S ≃ᵐ S)}

def hit {Ω : Type*} (B : Set Ω) : Ω → ℝ := B.indicator (fun _ => 1)

lemma hit_meas {Ω : Type*} [MeasurableSpace Ω] {B : Set Ω} (m : MeasurableSet B) :
    Measurable (hit B) := measurable_const.indicator m

lemma hit_bounds {Ω : Type*} (B : Set Ω) (x : Ω) : 0 ≤ hit B x ∧ hit B x ≤ 1 := by
  by_cases hx : x ∈ B <;> simp [hit,hx]

lemma hit_norm {Ω : Type*} (B : Set Ω) (x : Ω) : ‖hit B x‖ ≤ 1 := by
  rw [Real.norm_eq_abs,abs_of_nonneg (hit_bounds B x).1]
  exact (hit_bounds B x).2

lemma integral_bdd_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p f : Ω → ℝ} (mp : Measurable p) (bp : ∀ x, ‖p x‖ ≤ 1)
    (mf : Measurable f) (bf : ∀ x, ‖f x‖ ≤ 1) :
    Integrable (fun x => p x * f x) μ :=
  EquivariantThinning.Boxes.int_bdd (mp.mul mf) fun x => by
    rw [norm_mul]
    exact (mul_le_mul (bp x) (bf x) (norm_nonneg _) zero_le_one).trans (by simp)

structure Weights (G : Set (S ≃ᵐ S)) (n : ℕ) (J : Type*) [Fintype J] where
  p : J → Tuple S n → ℝ
  meas : ∀ j, Measurable (p j)
  stable : ∀ j, Invariant G (p j)
  nonneg : ∀ j x, 0 ≤ p j x
  total : ∀ x, ∑ j, ∑ π : Perm n, p j (perm π x) = 1

structure Decision (ν : Measure S) (G : Set (S ≃ᵐ S)) (n : ℕ) (J : Type*) where
  D : J → Perm n → Set (Tuple S n)
  meas : ∀ j π, MeasurableSet (D j π)
  stable : ∀ j π, Stable G (D j π)
  relabel : ∀ j π σ x, perm σ x ∈ D j π ↔ x ∈ D j (σ * π)
  unique : ∀ x j π k σ, x ∈ D j π → x ∈ D k σ → j = k ∧ π = σ
  cover : ∀ᵐ x ∂iid ν n, ∃ j π, x ∈ D j π

variable [Fintype J]

lemma Weights.bound (w : Weights G n J) (j : J) (x : Tuple S n) : ‖w.p j x‖ ≤ 1 := by
  rw [Real.norm_eq_abs,abs_of_nonneg (w.nonneg _ _)]
  have h : ∑ u : J × Perm n, w.p u.1 (perm u.2 x) = 1 := by
    rw [Fintype.sum_prod_type]
    exact w.total x
  rw [← h]
  exact Finset.single_le_sum (f := fun u : J × Perm n => w.p u.1 (perm u.2 x))
    (fun _ _ => w.nonneg _ _) (Finset.mem_univ (j,1))

variable (C : OrderCode ν G n) (w : Weights G n J)

/-- Pointwise weight after restriction to the ordering chart. -/
def localWeight (u : J × Perm n) (x : Tuple S n) :=
  hit (chart C) x * w.p u.1 (perm u.2 x)

lemma localWeight_meas (u : J × Perm n) : Measurable (localWeight C w u) :=
  (hit_meas (chart_meas C)).mul ((w.meas u.1).comp (meas_perm _))

lemma localWeight_total (x : Tuple S n) :
    ∑ u : J × Perm n, localWeight C w u x = hit (chart C) x := by
  simp only [localWeight,Fintype.sum_prod_type,← Finset.mul_sum,w.total,mul_one]

structure ChartDecision where
  sets : J × Perm n → Set (Tuple S n)
  meas : ∀ u, MeasurableSet (sets u)
  stable : ∀ u, Stable G (sets u)
  sub : ∀ u, sets u ⊆ chart C
  unique : ∀ x ∈ chart C, ∃! u, x ∈ sets u
  law : ∀ u, ∀ f ∈ Tests (Fin n) S,
    ∫ x, hit (sets u) x * f x ∂iid ν n = ∫ x, localWeight C w u x * f x ∂iid ν n

lemma exists_chart_decision [IsProbabilityMeasure ν] [NeZero n]
    (hG : ∀ g ∈ G, MeasurePreserving g ν ν) : Nonempty (ChartDecision C w) := by
  have stable (u : J × Perm n) : Invariant G (localWeight C w u) := by
    intro g hg x
    by_cases hx : x ∈ chart C
    · simp [localWeight,hit,hx,(chart_stable C g hg x).mpr hx,perm_move,w.stable _ g hg]
    · simp [localWeight,hit,hx,mt (chart_stable C g hg x).mp hx]
  have pos (u : J × Perm n) (x : Tuple S n) : 0 ≤ localWeight C w u x :=
    mul_nonneg (hit_bounds _ _).1 (w.nonneg _ _)
  obtain ⟨D,md,sd,sub,unique,_,law⟩ :=
    finite_decisions (fun g hg _ => hG g hg) C.meas C.diffuse C.stable
      (chart C) (localWeight C w) (localWeight_meas C w) stable pos (localWeight_total C w)
  exact ⟨⟨D,md,sd,sub,unique,fun u f hf => law u f hf.1 hf.2.2 ⟨1,hf.2.1⟩⟩⟩

namespace ChartDecision
variable {C w} (R : ChartDecision C w)

def event (j : J) (π : Perm n) : Set (Tuple S n) :=
  {x | ∃ τ : Perm n, perm τ x ∈ R.sets (j,τ⁻¹ * π)}

lemma event_meas (j : J) (π : Perm n) : MeasurableSet (R.event j π) := by
  simp only [event,ofPred_exists]
  exact MeasurableSet.iUnion fun τ => (R.meas _).preimage (meas_perm τ)

lemma event_stable (j : J) (π : Perm n) : Stable G (R.event j π) := by
  intro g hg x
  simp only [event, mem_ofPred_eq,perm_move,R.stable _ g hg]

lemma event_relabel (j : J) (π σ : Perm n) (x : Tuple S n) :
    perm σ x ∈ R.event j π ↔ x ∈ R.event j (σ * π) := by
  constructor
  · rintro ⟨τ,ht⟩
    refine ⟨σ * τ,?_⟩
    simpa only [mul_inv_rev,mul_assoc,inv_mul_cancel_left,perm_mul] using ht
  · rintro ⟨τ,ht⟩
    refine ⟨σ⁻¹ * τ,?_⟩
    simpa only [mul_inv_rev,inv_inv,mul_assoc,perm_mul,mul_inv_cancel_left] using ht

lemma event_unique (x : Tuple S n) (j : J) (π : Perm n) (k : J) (σ : Perm n)
    (h : x ∈ R.event j π) (h' : x ∈ R.event k σ) : j = k ∧ π = σ := by
  obtain ⟨τ,ht⟩ := h
  obtain ⟨υ,hu⟩ := h'
  have eq := chart_unique C (R.sub _ ht) (R.sub _ hu)
  subst υ
  have same := (R.unique _ (R.sub _ ht)).unique ht hu
  simp only [Prod.mk.injEq,mul_right_inj] at same
  exact same

def decision : Decision ν G n J where
  D := R.event
  meas := R.event_meas
  stable := R.event_stable
  relabel := R.event_relabel
  unique := R.event_unique
  cover := by
    filter_upwards [chart_cover C] with x hx
    obtain ⟨τ,ht⟩ := hx
    obtain ⟨⟨j,π⟩,hj,_⟩ := R.unique _ ht
    exact ⟨j,τ * π,τ,by simpa using hj⟩

lemma event_sum (j : J) (π : Perm n) (x : Tuple S n) :
    hit (R.event j π) x =
      ∑ τ : Perm n, hit (R.sets (j,τ⁻¹*π)) (perm τ x) := by
  by_cases h : x ∈ R.event j π
  · obtain ⟨τ,ht⟩ := h
    rw [Finset.sum_eq_single τ]
    · have h : x ∈ R.event j π := ⟨τ,ht⟩
      simp only [hit,indicator_of_mem ht,indicator_of_mem h]
    · intro σ _ hs
      exact indicator_of_notMem (fun hx => hs (chart_unique C (R.sub _ hx) (R.sub _ ht))) _
    · simp
  rw [hit,indicator_of_notMem h]
  exact (Finset.sum_eq_zero (fun τ _ => indicator_of_notMem (fun hx => h ⟨τ,hx⟩) _)).symm

variable [IsProbabilityMeasure ν]

lemma branch_integral (j : J) (π τ : Perm n) (f : Tuple S n → ℝ)
    (hf : f ∈ Tests (Fin n) S) :
    (∫ x, hit (R.sets (j,τ⁻¹*π)) (perm τ x) * f x ∂iid ν n) =
      ∫ x, hit (chart C) (perm τ x) * w.p j (perm π x) * f x ∂iid ν n := by
  let u := (j,τ⁻¹*π)
  have mt := hf.1.comp (meas_perm τ⁻¹)
  have left := perm_integral (ν := ν) ((hit_meas (R.meas u)).mul mt) τ
  have right := perm_integral (ν := ν) ((localWeight_meas C w u).mul mt) τ
  have eq := left.trans ((R.law u _ (test_perm hf τ⁻¹)).trans right.symm)
  simpa only [u,Pi.mul_apply,localWeight,Function.comp_apply,perm_mul,mul_inv_cancel_left,
    mul_inv_cancel,perm_one] using eq

lemma event_law (j : J) (π : Perm n) (f : Tuple S n → ℝ)
    (hf : f ∈ Tests (Fin n) S) :
    (∫ x, hit (R.event j π) x * f x ∂iid ν n) =
      ∫ x, w.p j (perm π x) * f x ∂iid ν n := by
  have it (τ : Perm n) (_ : τ ∈ Finset.univ) :
      Integrable (fun x => hit (R.sets (j,τ⁻¹*π)) (perm τ x) * f x) (iid ν n) :=
    integral_bdd_mul ((hit_meas (R.meas _)).comp (meas_perm _))
      (fun _ => hit_norm _ _) hf.1 hf.2.1
  have it' (τ : Perm n) (_ : τ ∈ Finset.univ) :
      Integrable (fun x => hit (chart C) (perm τ x) * w.p j (perm π x) * f x) (iid ν n) := by
    apply integral_bdd_mul _ _ hf.1 hf.2.1
    · exact ((hit_meas (chart_meas C)).comp (meas_perm _)).mul
        ((w.meas j).comp (meas_perm π))
    · intro x
      rw [norm_mul]
      exact (mul_le_mul (hit_norm _ _) (w.bound _ _) (norm_nonneg _) zero_le_one).trans
        (by simp)
  simp_rw [R.event_sum,Finset.sum_mul]
  rw [integral_finsetSum _ it]
  simp_rw [R.branch_integral j π _ f hf]
  rw [← integral_finsetSum _ it']
  apply integral_congr_ae
  filter_upwards [chart_cover C] with x hx
  obtain ⟨τ,ht⟩ := hx
  rw [Finset.sum_eq_single τ]
  · simp only [hit,indicator_of_mem ht,one_mul]
  · intro σ _ hs
    have no : perm σ x ∉ chart C := fun h => hs (chart_unique C h ht)
    simp [hit,no]
  · simp

end ChartDecision

include C in
theorem orbit_purification [IsProbabilityMeasure ν] [NeZero n]
    (hG : ∀ g ∈ G, MeasurePreserving g ν ν) :
    ∃ R : Decision ν G n J, ∀ j π, ∀ f ∈ Tests (Fin n) S,
      (∫ x, hit (R.D j π) x * f x ∂iid ν n) =
        ∫ x, w.p j (perm π x) * f x ∂iid ν n := by
  obtain ⟨R⟩ := exists_chart_decision C w hG
  exact ⟨R.decision,R.event_law⟩

end PoissonGroups
