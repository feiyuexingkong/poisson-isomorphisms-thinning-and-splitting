module

public import MarkTuple
public import SelectDecision

@[expose] public section

/-!
# Laws of ordered coordinates within a purified decision

Constant decision weights give the product law on every proper list of
coordinates. Combining this with the spare seed gives the iid marked
product on that list, including the empty list.
-/

open MeasureTheory Set Function Filter IIDCloud EquivariantThinning.Cube
open UniversalPoisson.Codes
open scoped ENNReal

noncomputable section
namespace PoissonGroups

variable {S J : Type*} [MeasurableSpace S] {ν : Measure S} {G : Set (S ≃ᵐ S)}
  {n k : ℕ} {D : Decision ν G n J} {w : J → ℝ} {j : J}

def FlatDecision (D : Decision ν G n J) (w : J → ℝ) :=
  ∀ j, ∀ f ∈ Tests (Fin n) S, (∫ x, hit (D.D j 1) x * f x ∂iid ν n) =
    w j * ∫ x, f x ∂iid ν n

variable [IsProbabilityMeasure ν]

theorem flat_decision [Fintype J] [NeZero n] (C : OrderCode ν G n)
    (hG : ∀ g ∈ G, MeasurePreserving g ν ν) (pos : ∀ j, 0 ≤ w j)
    (total : ∑ j, ∑ _ : Perm n, w j = 1) :
    ∃ D : Decision ν G n J, FlatDecision D w ∧
      ∃ u : J → Tuple S n → ℝ, ∀ j, Spare ν G (D.D j 1) (u j) := by
  let W : Weights G n J := ⟨fun j _ => w j,fun _ => measurable_const,
    fun _ _ _ _ => rfl,fun j _ => pos j,fun _ => total⟩
  obtain ⟨R,law⟩ := orbit_purification C W hG
  refine ⟨R,?_,R.spare C hG⟩
  intro j f hf
  rw [law j 1 _ hf]
  exact integral_const_mul _ _

lemma FlatDecision.proj (h : FlatDecision D w) (e : Port k n) (lt : k < n) (j : J) :
    ((iid ν n).restrict (D.D j 1)).map (fun x => x ∘ e) =
      ENNReal.ofReal (w j) • iid ν k := by
  ext V mv
  let A := (fun x : Tuple S n => x ∘ e) ⁻¹' V
  have ma := mv.preimage (proj_meas e)
  have test : hit A ∈ Tests (Fin n) S := by
    obtain ⟨i,hi⟩ := Marked.proper_omits (S := S) e lt
    refine ⟨hit_meas ma,hit_norm _,i,?_⟩
    intro x y same
    exact congrArg (hit V) (hi x y same)
  have p := h j (hit A) test
  have eq (x) : hit (D.D j 1) x * hit A x = hit (A ∩ D.D j 1) x := by
    by_cases hx : x ∈ D.D j 1 <;> by_cases hy : x ∈ A <;> simp [hit,hx,hy]
  simp_rw [eq] at p
  have q : (iid ν n).real (A ∩ D.D j 1) = w j * (iid ν n).real A := by
    rw [← integral_indicator_one (ma.inter (D.meas j 1)),← integral_indicator_one ma]
    exact p
  rw [Measure.map_apply (proj_meas e) mv,Measure.restrict_apply ma,smul_apply,smul_eq_mul,
    ← ofReal_measureReal (measure_ne_top (iid ν n) _),q,
    (mp_proj ν e.injective).measureReal_preimage mv.nullMeasurableSet,
    ENNReal.ofReal_mul' measureReal_nonneg,ofReal_measureReal (measure_ne_top _ _)]

lemma FlatDecision.marked (h : FlatDecision D w) (e : Port k n) (lt : k < n)
    {u : Tuple S n → ℝ} (seed : Spare ν G (D.D j 1) u) :
    ((iid ν n).restrict (D.D j 1)).map (fun x => Marked.attach (x ∘ e,u x)) =
      ENNReal.ofReal (w j) • iid (ν.prod unitLaw) k := by
  have joint := spare_joint seed (proj_meas e) (Marked.proper_omits e lt)
  rw [h.proj e lt,Measure.prod_smul_left] at joint
  change ((iid ν n).restrict (D.D j 1)).map
    (Marked.attach ∘ (fun x => (x ∘ e,u x))) = _
  rw [← Measure.map_map Marked.measurable_attach ((proj_meas e).prodMk seed.meas),
    joint,Measure.map_smul _ Marked.measurable_attach.aemeasurable,(Marked.attach_mp ν k).map_eq]

end PoissonGroups
