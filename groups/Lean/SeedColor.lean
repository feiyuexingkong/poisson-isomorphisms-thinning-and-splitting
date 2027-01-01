module

public import SeedFavorable
public import SeedMeasurable

@[expose] public section

/-!
# Simultaneous deterministic marking on a countable hierarchy

An independent field of input blocks is partitioned by the same finite
assignment on each block. Each output field has its own marked product
law. Dependence between sites in the algorithm is allowed.
-/

open MeasureTheory Set Filter Function IIDCloud EquivariantThinning.Cube
open UniversalPoisson.Codes FinitePoissonSplitting
open scoped ENNReal

noncomputable section
namespace PoissonGroups
namespace Binary

variable {I S : Type*} [MeasurableSpace S] {m : ℕ}

omit [MeasurableSpace S] in
lemma donor_iff {X A B : Cloud S} (h : Allocated X A B) :
    A.card < X.card ↔ B ≠ ∅ := by
  constructor
  · intro e hb
    have eq : X = A := by
      ext z
      simpa [hb] using (h z).1
    exact lt_irrefl _ (by rwa [eq] at e)
  intro hb
  have ne : B.pts.Nonempty := Finset.ne_empty_iff_nonempty.mp (fun e => hb (Cloud.ext e))
  obtain ⟨x,hx⟩ := ne
  refine Finset.card_lt_card ⟨fun z hz => (h z).1.mpr (Or.inl hz),?_⟩
  exact fun sub => (h x).2 (sub ((h x).1.mpr (Or.inr hx))) hx

omit [MeasurableSpace S] in
lemma swap_alloc {X A B : Cloud S} (h : Allocated X A B) : Allocated X B A := by
  intro z
  have := h z
  tauto

variable [StandardBorelSpace S] {ν : Measure S} [IsProbabilityMeasure ν]
  [NullSingletonClass ν] {G : Set (S ≃ᵐ S)} {F H : Cloud S → Cloud S}
  {R : Cloud S → Report S m} {a b : ℝ}

variable [Countable I] [Infinite I] [MeasurableSpace I] [MeasurableSingletonClass I]
  (N : Nest I) (K : Frames I S m)

def color (ν : Measure S) (R : Cloud S → Report S m) :=
  markField R (N.route K) (N.source K ν)

theorem color_mp (q : AdequateFrames ν K) (h : Detail ν G m F R)
    (ha : 0 < a) (hb : 0 < b)
    [IsProbabilityMeasure (process ν (a+b))]
    [IsProbabilityMeasure (process (ν.prod unitLaw) a)]
    (law : (process ν (a+b)).map F = process ν a)
    (law' : MeasurePreserving H (process ν (a+b)) (process ν b))
    (part : ∀ X, Allocated X (F X) (H X)) (sm : SmallRule F m) :
    MeasurePreserving (color N K ν R)
      (Measure.infinitePi fun _ => process ν (a+b))
      (Measure.infinitePi fun _ => process (ν.prod unitLaw) a) := by
  have := process_probability ν ha.le
  let μ := process ν (a+b)
  let ρ := μ.map (Prod.fst ∘ R)
  have ip : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff h.meas.fst.aemeasurable).mpr
    (inferInstance : IsProbabilityMeasure μ)
  have fp : MeasurePreserving F μ (process ν a) :=
    ⟨by rw [← funext h.actual]; exact h.meas.fst.fst,law⟩

  have u : ρ.real {z | ¬ active z} < 1 := by
    have e : (Prod.fst ∘ R) ⁻¹' {z | ¬ active z} = Marked.blank H := by
      ext X
      simp only [mem_preimage,mem_ofPred_eq,comp_apply,active,h.actual,h.size,
        donor_iff (part X),not_not,ne_eq,Marked.blank,mem_singleton_iff]
    rw [show ρ = μ.map (Prod.fst ∘ R) from rfl,measureReal_def,
      Measure.map_apply (measurable_fst.comp h.meas) (show MeasurableSet {z : Sight S m | ¬ active z} from measurable_active.compl),e]
    change μ.real (Marked.blank H) < 1
    rw [Marked.blank_prob law']
    exact Real.exp_lt_one_iff.mpr (neg_neg_of_pos hb)
  have t : ρ.real {z | z.1 = ∅} < 1 := by
    have e : (Prod.fst ∘ R) ⁻¹' {z | z.1 = ∅} = Marked.blank F := by
      ext X
      simp [Marked.blank,h.actual]
    rw [show ρ = μ.map (Prod.fst ∘ R) from rfl,measureReal_def,
      Measure.map_apply (measurable_fst.comp h.meas)
        (measurableSet_eq_fun measurable_fst measurable_const),e]
    change μ.real (Marked.blank F) < 1
    rw [Marked.blank_prob fp]
    exact Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha)
  have hq := h.favorable (r := a+b) (ρ := ρ) rfl sm u t q
  have both : ∀ᵐ p ∂(Measure.infinitePi (fun _ : I => ρ)).prod (seeds I),
      Serves (N.route K) p := by
    filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae hq,
      measurePreserving_snd.quasiMeasurePreserving.ae (tags_distinct I)] with p hp ht
    exact N.serves hp ht
  have e : μ.map (fun X => (R X).1.1) = process ν a := by simp only [h.actual]; exact law
  exact field_mp (ρ := ρ) h.meas rfl (h.fresh _) e (N.route_meas K)
    (N.source_meas K ν) (hq.mono fun _ => N.works ν) both

end Binary
end PoissonGroups
