module

public import CodeBorel
public import CodeCompression

@[expose] public section

/-! # The first unused uniform remains independent of the full stopped record -/
open MeasureTheory Set Filter Function
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry.Segment

variable {E : Type*} [MeasurableSpace E]


open UniversalPoisson.Codes

variable {L R : Set E} {μ : Measure E} [IsProbabilityMeasure μ]

abbrev marked (A : Set E) : Set (E × ℝ) := Prod.fst ⁻¹' A

omit [IsProbabilityMeasure μ] in
lemma Colors.marked (c : Colors μ L R) :
    Colors (μ.prod unitLaw) (marked L) (marked R) := by
  have p : MeasurePreserving Prod.fst (μ.prod unitLaw) μ := measurePreserving_fst
  refine ⟨measurable_fst c.left,measurable_fst c.right,
    c.disjoint.preimage Prod.fst,?_,?_⟩
  · exact (p.measure_preimage c.left.nullMeasurableSet).trans_ne c.pl
  · exact (p.measure_preimage c.right.nullMeasurableSet).trans_ne c.pr

def residual (p : Piece (E × ℝ)) := (p.2 0).2

lemma residual_meas : Measurable (residual (E := E)) :=
  sigma_meas fun n => by
    change Measurable (fun x : Fin (n+2) → E × ℝ => (x 0).2)
    fun_prop

lemma merge_first (μ : Measure E) [IsProbabilityMeasure μ] (n : ℕ) :
    MeasurePreserving (fun x : Fin (n+2) → E × ℝ => (Prod.fst ∘ x,(x 0).2))
      (finite (μ.prod unitLaw) (n+2)) ((finite μ (n+2)).prod unitLaw) := by
  have f := measurePreserving_arrowProdEquivProdArrow E ℝ (Fin (n+2))
    (fun _ => μ) (fun _ => unitLaw)
  have g := (MeasurePreserving.id (finite μ (n+2))).prod
    (measurePreserving_eval (fun _ : Fin (n+2) => unitLaw) 0)
  exact g.comp f

/-- The equality is for the full stopped record, including the random number
of entries and their order. No atomlessness is assumed for the input gaps. -/
theorem residual_joint (c : Colors μ L R) :
    MeasurePreserving (fun p => (relabel Prod.fst p,residual p))
      (law (μ.prod unitLaw) (marked L) (marked R)) ((law μ L R).prod unitLaw) := by
  let := law_prob c
  have m : Measurable (fun p : Piece (E × ℝ) => (relabel Prod.fst p,residual p)) :=
    (relabel_meas measurable_fst).prodMk residual_meas
  refine ⟨m,?_⟩
  symm
  apply Measure.prod_eq
  intro A B ha hb
  rw [Measure.map_apply m (ha.prod hb),law,law,
    Measure.sum_apply _ (m (ha.prod hb)),Measure.sum_apply _ ha,← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro n
  rw [Measure.map_apply (mk_meas n) (m (ha.prod hb)),Measure.map_apply (mk_meas n) ha,
    Measure.restrict_apply (mk_meas n (m (ha.prod hb))),Measure.restrict_apply (mk_meas n ha)]
  have d := merge_first μ n
  have t := ((mk_meas n ha).inter (good_meas c.left c.right n)).prod hb
  have eq := d.measure_preimage t.nullMeasurableSet
  rw [Measure.prod_prod] at eq
  refine Eq.trans (congrArg (finite (μ.prod unitLaw) (n+2)) ?_) eq
  ext x
  change ((relabel Prod.fst (⟨n,x⟩ : Piece (E × ℝ)) ∈ A ∧
    residual (⟨n,x⟩ : Piece (E × ℝ)) ∈ B) ∧ x ∈ good (marked L) (marked R) n) ↔
    (((⟨n,Prod.fst ∘ x⟩ : Piece E) ∈ A ∧ Prod.fst ∘ x ∈ good L R n) ∧ (x 0).2 ∈ B)
  exact and_right_comm

theorem marked_law (c : Colors μ L R) :
    MeasurePreserving (relabel Prod.fst) (law (μ.prod unitLaw) (marked L) (marked R))
      (law μ L R) :=
  relabel_law c measurePreserving_fst rfl rfl

omit [MeasurableSpace E] in
lemma duration_relabel (len : E → ℝ) (p : Piece (E × ℝ)) :
    duration (len ∘ Prod.fst) p = duration len (relabel Prod.fst p) := rfl

theorem marked_duration (c : Colors μ L R) {len : E → ℝ} (h : Measurable len) :
    MeasurePreserving (duration (len ∘ Prod.fst))
      (law (μ.prod unitLaw) (marked L) (marked R)) ((law μ L R).map (duration len)) := by
  have f : MeasurePreserving (duration len) (law μ L R) ((law μ L R).map (duration len)) :=
    ⟨duration_meas h,rfl⟩
  exact f.comp (marked_law c)

theorem residual_total (c : Colors μ L R) {len : E → ℝ} (h : Measurable len) :
    MeasurePreserving (fun p => (duration (len ∘ Prod.fst) p,residual p))
      (law (μ.prod unitLaw) (marked L) (marked R))
      (((law μ L R).map (duration len)).prod unitLaw) := by
  have f : MeasurePreserving (duration len) (law μ L R) ((law μ L R).map (duration len)) :=
    ⟨duration_meas h,rfl⟩
  let := law_prob c
  exact (f.prod (MeasurePreserving.id unitLaw)).comp (residual_joint c)

theorem record_compression [StandardBorelSpace E] (c : Colors μ L R)
    {len : E → ℝ} (h : Measurable len) :
    Nonempty (Compression (law (μ.prod unitLaw) (marked L) (marked R))
      (duration (len ∘ Prod.fst))) := by
  let := law_prob c.marked
  apply compression_exists (duration_meas (h.comp measurable_fst)) residual_meas
  rw [(marked_duration c h).map_eq]
  exact (residual_total c h).map_eq

end RenewalSymmetry.Segment
