module

public import SeedEvents
public import SeedValidation
public import SeedFieldLaw
public import Attainment

@[expose] public section

/-! # Almost sure availability and uniqueness of the frames -/

open MeasureTheory Set Filter Function IIDCloud EquivariantThinning.Cube
open UniversalPoisson.Codes FinitePoissonSplitting
open scoped ENNReal

noncomputable section
namespace PoissonGroups
namespace Binary

variable {I S : Type*} [MeasurableSpace S] [StandardBorelSpace S] {m : ℕ}
  {ν : Measure S} [IsProbabilityMeasure ν] [NullSingletonClass ν]
  {G : Set (S ≃ᵐ S)} {F : Cloud S → Cloud S} {R : Cloud S → Report S m}
  {K : Frames I S m} {ρ : Measure (Sight S m)} [IsProbabilityMeasure ρ]
  {r : ℝ}

structure AdequateFrames (ν : Measure S) (K : Frames I S m) : Prop where
  clear : ∀ i, ∃ D : Set (OptFrame S m), MeasurableSet D ∧
    (∀ᵐ t ∂iid ν m, Sum.inr t ∈ D) ∧ ∀ z ∈ D, Injective (uncurry (K.key i z))
  label : ∀ a, ∀ᵐ t ∂iid ν m, K.label (Sum.inr t) ≠ a

def SmallRule (F : Cloud S → Cloud S) (m : ℕ) :=
  (∀ X, X.card ≤ m → F X = X) ∨ ∀ X, X.card ≤ m → F X = ∅

omit [IsProbabilityMeasure ρ] in
lemma Detail.good_set (h : Detail ν G m F R)
    (eq : (process ν r).map (Prod.fst ∘ R) = ρ)
    {D : Set (OptFrame S m)} (mD : MeasurableSet D) (full : ∀ᵐ t ∂iid ν m, Sum.inr t ∈ D) :
    ∀ᵐ v ∂ρ, large v → v.2.2 ∈ D := by
  have mp : MeasurableSet {v : Sight S m | large v → v.2.2 ∈ D} := by
    simp only [imp_iff_not_or,ofPred_or]
    exact (measurableSet_lt measurable_const measurable_snd.fst).compl.union
      (measurable_snd.snd mD)
  rw [← eq]
  exact (ae_map_iff h.meas.fst.aemeasurable mp).mpr (h.frame r D mD full)

lemma Detail.occupants (h : Detail ν G m F R)
    (eq : (process ν r).map (Prod.fst ∘ R) = ρ) (sm : SmallRule F m)
    [Countable I] :
    ∀ᵐ v ∂Measure.infinitePi (fun _ : I => ρ),
      ∀ i j, targets v i ≠ ∅ → donor v j → ready v i ∨ ready v j := by
  let p : Cloud S → Sight S m := Prod.fst ∘ R
  have mp : MeasurePreserving p (process ν r) ρ := ⟨h.meas.fst,eq⟩
  have test (P : Sight S m → Prop) (mP : MeasurableSet {z | P z})
      (ok : ∀ X, P (p X)) : ∀ᵐ v ∂Measure.infinitePi (fun _ : I => ρ), ∀ i, P (v i) := by
    have q : ∀ᵐ z ∂ρ, P z := by
      rw [← eq]
      exact (ae_map_iff mp.measurable.aemeasurable mP).mpr (Eventually.of_forall ok)
    exact ae_all_iff.mpr fun i =>
      (measurePreserving_eval_infinitePi (fun _ : I => ρ) i).quasiMeasurePreserving.ae q
  have ml : MeasurableSet {v : Sight S m | large v} :=
    measurableSet_lt measurable_const measurable_snd.fst

  rcases sm with sm|sm
  · have m1 : MeasurableSet {z : Sight S m | active z → large z} := by
      simp only [imp_iff_not_or,ofPred_or]
      exact measurable_active.compl.union ml
    have w (X) : active (p X) → large (p X) := by
      change (R X).1.1.card < (R X).1.2.1 → m < (R X).1.2.1
      rw [h.actual,h.size]
      intro t
      exact lt_of_not_ge fun l => by rw [sm _ l] at t; exact lt_irrefl _ t
    filter_upwards [test _ m1 w] with v hv
    exact fun _ j _ d => Or.inr (hv j d)
  · have m1 : MeasurableSet {z : Sight S m | z.1 ≠ ∅ → large z} := by
      simp only [imp_iff_not_or,ofPred_or,ne_eq,not_not]
      exact (measurableSet_eq_fun measurable_fst measurable_const).union ml
    have w (X) : (p X).1 ≠ ∅ → large (p X) := by
      change (R X).1.1 ≠ ∅ → m < (R X).1.2.1
      rw [h.actual,h.size]
      exact fun a => lt_of_not_ge fun l => a (sm _ l)
    filter_upwards [test _ m1 w] with v hv
    exact fun i _ a _ => Or.inl (hv i a)

variable [Countable I] [Infinite I]

theorem Detail.favorable (h : Detail ν G m F R)
    (eq : (process ν r).map (Prod.fst ∘ R) = ρ) (sm : SmallRule F m)
    (u : ρ.real {v | ¬ active v} < 1) (t : ρ.real {v | v.1 = ∅} < 1)
    (q : AdequateFrames ν K) :
    ∀ᵐ v ∂Measure.infinitePi (fun _ : I => ρ), Favorable K v := by
  have lab (a : ℝ) : ∀ᵐ z ∂ρ, large z → K.label z.2.2 ≠ a :=
    h.good_set eq (K.label_meas (measurableSet_singleton a).compl) (q.label a)
  have ml : MeasurableSet {z : Sight S m | large z} :=
    measurableSet_lt measurable_const measurable_snd.fst
  have mt : MeasurableSet {v : Sight S m | v.1 ≠ ∅} :=
    (measurableSet_eq_fun measurable_fst measurable_const).compl
  have U := some_site I measurable_active u
  have A := some_site I (ρ := ρ) mt (by simpa only [ne_eq,not_not] using t)
  have V (i : I) : ∀ᵐ v ∂Measure.infinitePi (fun _ : I => ρ),
      ready v i → Injective (uncurry (K.key i (v i).2.2)) := by
    obtain ⟨D,md,d,injd⟩ := q.clear i
    filter_upwards [(measurePreserving_eval_infinitePi (fun _ : I => ρ) i).quasiMeasurePreserving.ae
      (h.good_set eq md d)] with v hv using fun l => injd _ (hv l)
  filter_upwards [U,A,ae_all_iff.mpr V,
    labels_distinct I (K.label_meas.comp measurable_snd.snd) ml lab,
    h.occupants (I := I) eq sm] with v hv ha hV ap pair
  refine ⟨hV,ap,?_,hv,pair⟩
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := hv
  exact (pair i j hi hj).elim (fun a => ⟨i,a⟩) (fun a => ⟨j,a⟩)

end Binary
end PoissonGroups
