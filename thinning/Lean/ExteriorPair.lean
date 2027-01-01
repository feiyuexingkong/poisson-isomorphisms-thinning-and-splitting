module

public import PriceBalance
public import Mathlib.Probability.ConditionalProbability

@[expose] public section

/-!
# Conditional pair selection on an invariant subset
-/
open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal
noncomputable section
namespace EquivariantThinning
namespace TV

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} [IsProbabilityMeasure ν]
variable {G : Set (S ≃ᵐ S)} {H : Set S} {D W : Set (S × S)}

lemma cond_pair_prob (hp : 0 < ν.real H) : IsProbabilityMeasure ν[|H] :=
  cond_isProbabilityMeasure fun e => hp.ne' (by simp [Measure.real,e])

lemma cond_pair_prod (m : MeasurableSet H) (hp : 0 < ν.real H) :
    (ν[|H]).prod ν[|H] = (ν.prod ν)[|H ×ˢ H] := by
  have h := cond_pair_prob hp
  apply Measure.prod_eq
  intro A B _ _
  rw [cond_apply (m.prod m),cond_apply m,cond_apply m,prod_inter_prod,
    Measure.prod_prod,Measure.prod_prod,
    ENNReal.mul_inv (Or.inr (measure_ne_top _ _)) (Or.inl (measure_ne_top _ _))]
  ac_rfl

lemma cond_real (ν : Measure S) [IsProbabilityMeasure ν] (m : MeasurableSet H)
    (B : Set S) : (ν[|H]).real B * ν.real H = ν.real (H ∩ B) := by
  simpa only [measureReal_def,ENNReal.toReal_mul] using
    congrArg ENNReal.toReal (cond_mul_eq_inter m B ν)

lemma cond_prod_real (m : MeasurableSet H) (hp : 0 < ν.real H) (B : Set (S × S)) :
    ((ν[|H]).prod ν[|H]).real B * (ν.real H * ν.real H) =
      (ν.prod ν).real (H ×ˢ H ∩ B) := by
  rw [cond_pair_prod m hp,← measureReal_prod_prod,cond_real _ (m.prod m)]

omit [IsProbabilityMeasure ν] in
lemma cond_preserving (hG : ∀ g ∈ G, MeasurePreserving g ν ν)
    (m : MeasurableSet H) (s : ∀ g ∈ G, ∀ x, g x ∈ H ↔ x ∈ H) :
    ∀ g ∈ G, MeasurePreserving g ν[|H] ν[|H] := by
  intro g hg
  refine ⟨g.measurable,?_⟩
  ext B mb
  have e : H ∩ g ⁻¹' B = g ⁻¹' (H ∩ B) := by
    ext x
    exact and_congr (s g hg x).symm Iff.rfl
  rw [Measure.map_apply g.measurable mb,cond_apply m,cond_apply m,e,
    (hG g hg).measure_preimage (m.inter mb).nullMeasurableSet]

omit [IsProbabilityMeasure ν] in
lemma cond_statistic (hd : PairStatistic ν G) (H : Set S) : PairStatistic ν[|H] G := by
  obtain ⟨r,mr,dr,sr,ir⟩ := hd
  refine ⟨r,mr,?_,sr,ir⟩
  have ac : ν[|H] ≪ ν := cond_absolutelyContinuous
  filter_upwards [ac.ae_le dr] with x hx
  exact fun t => ac.ae_le (hx t)

/-- The original orientation provides a lower bound after restriction.
No maximality on the restricted space is required. -/
theorem within_choice (hG : ∀ g ∈ G, MeasurePreserving g ν ν)
    (hd : PairStatistic ν G) (ad : Admissible G D) (m : MeasurableSet H)
    (s : ∀ g ∈ G, ∀ x, g x ∈ H ↔ x ∈ H) (hp : 0 < ν.real H) :
    ∃ W, Admissible G W ∧ ∀ E, MeasurableSet E →
      2 * firstMass ν (H ×ˢ H ∩ W) E =
        (ν.prod ν).real (H ×ˢ H ∩ covered D) * (ν.real (H ∩ E) / ν.real H) := by
  have h := cond_pair_prob hp
  obtain ⟨W,hw,law⟩ := pair_winner (cond_preserving hG m s) (cond_statistic hd H)
    measureReal_nonneg (covered_bound ν[|H] ad)
  refine ⟨W,hw,?_⟩
  intro E e
  have a := law E e
  rw [first_int hw.1 e] at a
  have b : (ν[|H]).real E = ν.real (H ∩ E) / ν.real H :=
    (eq_div_iff hp.ne').mpr (cond_real ν m E)
  rw [← b,← cond_prod_real m hp]
  unfold firstMass at a ⊢
  rw [inter_assoc,← cond_prod_real m hp,← mul_assoc,a]
  ring

def externalChoice (H : Set S) (W : Set (S × S)) :=
  (H ×ˢ H ∩ W) ∪ (H ×ˢ Hᶜ)

lemma external_admissible (m : MeasurableSet H)
    (s : ∀ g ∈ G, ∀ x, g x ∈ H ↔ x ∈ H) (hw : Admissible G W) :
    Admissible G (externalChoice H W) := by
  refine ⟨((m.prod m).inter hw.1).union (m.prod m.compl),?_,?_⟩
  · intro g hg x y
    simp only [externalChoice,mem_union,mem_inter_iff,mem_prod,mem_compl_iff,s _ hg,hw.2.1 _ hg]
  · intro x y a b
    rcases a with a|a <;> rcases b with b|b
    · exact hw.2.2 x y a.2 b.2
    · exact b.2 a.1.1
    · exact a.2 b.1.1
    · exact a.2 b.1

lemma external_mass (m : MeasurableSet H) {E : Set S} (e : MeasurableSet E) :
    firstMass ν (externalChoice H W) E =
      firstMass ν (H ×ˢ H ∩ W) E + ν.real (H ∩ E) * ν.real Hᶜ := by
  have dj : Disjoint ((H ×ˢ H ∩ W) ∩ Prod.fst ⁻¹' E) ((H ×ˢ Hᶜ) ∩ Prod.fst ⁻¹' E) :=
    disjoint_left.mpr fun _ a b => b.1.2 a.1.1.2
  have eq : (H ×ˢ Hᶜ) ∩ Prod.fst ⁻¹' E = (H ∩ E) ×ˢ Hᶜ := by
    ext p
    exact ⟨fun p => ⟨⟨p.1.1,p.2⟩,p.1.2⟩,fun p => ⟨⟨p.1.1,p.2⟩,p.1.2⟩⟩
  rw [firstMass,externalChoice,union_inter_distrib_right,measureReal_union dj
    ((m.prod m.compl).inter (e.preimage measurable_fst)),eq,measureReal_prod_prod]
  rfl

end TV
end EquivariantThinning
