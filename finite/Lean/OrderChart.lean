module

public import GroupCode

@[expose] public section

/-!
# An invariant ordering chart

Take the strict minimum over labelings. Every orbit has at most one
representative, and almost every input has one. All assertions about
uniqueness are pointwise, including on the exceptional set.
-/
open MeasureTheory Set Filter Function IIDCloud EquivariantThinning.Cube
noncomputable section
namespace PoissonGroups

variable {S : Type*} [MeasurableSpace S] {n : ℕ} {ν : Measure S}
  {G : Set (S ≃ᵐ S)}

omit [MeasurableSpace S] in
lemma perm_mul (π σ : Perm n) (x : Tuple S n) :
    perm σ (perm π x) = perm (π * σ) x := rfl

omit [MeasurableSpace S] in
@[simp] lemma perm_one (x : Tuple S n) : perm 1 x = x := rfl

lemma perm_move (π : Perm n) (g : S ≃ᵐ S) (x : Tuple S n) :
    perm π (move g x) = move g (perm π x) := rfl

lemma meas_perm (π : Perm n) : Measurable (perm π (S := S)) :=
  Measurable.of_eval fun i => measurable_pi_apply (π i)

def chart (C : OrderCode ν G n) : Set (Tuple S n) :=
  {x | ∀ π : Perm n, π ≠ 1 → C.value x < C.value (perm π x)}

variable (C : OrderCode ν G n)

lemma chart_meas : MeasurableSet (chart C) := by
  simp only [chart, ofPred_forall]
  exact MeasurableSet.iInter fun π => MeasurableSet.iInter fun _ =>
    measurableSet_lt C.meas (C.meas.comp (meas_perm π))

lemma chart_stable : Stable G (chart C) := by
  intro g hg x
  simp only [chart,mem_ofPred_eq,perm_move,C.stable g hg]

lemma chart_min {x : Tuple S n} {π σ : Perm n} (hx : perm π x ∈ chart C)
    (hne : π ≠ σ) : C.value (perm π x) < C.value (perm σ x) := by
  have hp : π⁻¹ * σ ≠ 1 := by
    intro he
    exact hne (inv_mul_eq_one.mp he)
  simpa only [perm_mul,mul_inv_cancel_left] using hx _ hp

lemma chart_unique {x : Tuple S n} {π σ : Perm n} (hx : perm π x ∈ chart C)
    (hy : perm σ x ∈ chart C) : π = σ := by
  by_contra hne
  exact lt_asymm (chart_min C hx hne) (chart_min C hy (Ne.symm hne))

lemma chart_cover : ∀ᵐ x ∂iid ν n, ∃ π : Perm n, perm π x ∈ chart C := by
  filter_upwards [C.distinct] with x hx
  obtain ⟨π,_,hp⟩ := Finset.exists_min_image Finset.univ
    (fun π : Perm n => C.value (perm π x)) Finset.univ_nonempty
  refine ⟨π,fun σ hs => ?_⟩
  rw [perm_mul]
  refine lt_of_le_of_ne (hp _ (Finset.mem_univ _)) ?_
  intro he
  have eq : π = π*σ := hx he
  exact hs (mul_left_cancel (eq.symm.trans (mul_one π).symm))

lemma test_perm {k : Tuple S n → ℝ} (hk : k ∈ Tests (Fin n) S) (π : Perm n) :
    (fun x => k (perm π x)) ∈ Tests (Fin n) S := by
  obtain ⟨mk,bk,i,hi⟩ := hk
  refine ⟨mk.comp (meas_perm π),fun _ => bk _,π i,?_⟩
  intro x y h
  exact hi _ _ fun j hj => h _ (fun eq => hj (π.injective eq))

lemma perm_integral [IsProbabilityMeasure ν] {f : Tuple S n → ℝ}
    (mf : Measurable f) (π : Perm n) :
    ∫ x, f (perm π x) ∂iid ν n = ∫ x, f x ∂iid ν n := by
  have mp := mp_perm ν π
  exact (integral_map mp.measurable.aemeasurable mf.aestronglyMeasurable).symm.trans
    (congrArg (fun μ => ∫ x, f x ∂μ) mp.map_eq)

end PoissonGroups
