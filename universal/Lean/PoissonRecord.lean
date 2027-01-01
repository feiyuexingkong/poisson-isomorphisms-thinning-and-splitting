module

public import LayerRecord

@[expose] public section

/-!
# Records of Poisson data inside a bounded cell

Here the data stored may be the entire configuration, or any jointly
measurable statistic, such as all the child counts at a branch.
Only the normalized reference measure is supplied to the encoder.
-/
open MeasureTheory MeasurableSpace Set Function Filter ProbabilityTheory Bornology
open scoped ENNReal NNReal
noncomputable section
namespace UniversalPoisson.Codes
open Config

variable {T E Z : Type*} [MeasurableSpace T] [MetricSpace E] [MeasurableSpace E]
    [MeasurableEq E] [MeasurableSpace Z] {K : T → Measure E}
    (c : Code T E K) (g : T × Config E → Z)

def readNode (p : (ℕ × T) × Stream) : Z := g (p.1.2,readLeaf c p)

theorem readNode_meas (mg : Measurable g) : Measurable (readNode c g) :=
  mg.comp (measurable_fst.snd.prodMk (readLeaf_meas c))

theorem node_record [StandardBorelSpace Z] (mg : Measurable g) :
    Nonempty (Record (readNode c g)) := has_record (readNode_meas c g mg)

variable {η : Measure E} [NullSingletonClass η] {r : ℝ≥0} {μ : Measure (Config E)}
    {A : Set E} {t : T}

theorem node_layer (P : Poisson η r μ)
    (ha : MeasurableSet A) (ba : IsBounded A) (h : η A ≠ 0)
    (hk : K t = normalized η A) (mg : Measurable g) (n : ℕ) :
    (μ.restrict (count A ⁻¹' {n})).map (fun x => g (t,cut A x)) =
      μ (count A ⁻¹' {n}) • observed (readNode c g) (n,t) := by
  have : IsProbabilityMeasure (K t) := by
    rw [hk]
    exact normalized_probability h (P.finite A ba)
  let G := fun x => g (t,x)
  have mh : Measurable G := mg.comp measurable_prodMk_left
  have ms : Measurable (fun w => readLeaf c ((n,t),w)) :=
    (readLeaf_meas c).comp measurable_prodMk_left
  have law : observed (readNode c g) (n,t) =
      ((IIDCloud.iid (normalized η A) n).map draw).map G := by
    change streamLaw.map (G ∘ fun w => readLeaf c ((n,t),w)) = _
    rw [← Measure.map_map mh ms,readLeaf_law,hk]
  change (μ.restrict (count A ⁻¹' {n})).map (G ∘ cut A) = _
  rw [law,← Measure.map_map mh (measurable_cut ha)]
  change (layer μ A n).map G = _
  rw [P.layer_iid ha ba h n,Measure.map_smul]
  exact mh.aemeasurable

theorem poisson_record (b : Record (readNode c g)) (P : Poisson η r μ)
    (ha : MeasurableSet A) (ba : IsBounded A) (h : η A ≠ 0)
    (hk : K t = normalized η A) (mg : Measurable g) :
    let E' := output b t (count A) (fun x => g (t,cut A x))
    (μ.prod unitLaw).map (fun p => (count A p.1,E' p)) =
      (μ.map (count A)).prod unitLaw ∧
    ∀ᵐ p ∂μ.prod unitLaw, g (t,readLeaf c ((count A p.1,t),word (E' p))) =
      g (t,cut A p.1) ∧ b.seed ((count A p.1,t),E' p) = p.2 := by
  have := P.prob
  have md : Measurable (fun x => g (t,cut A x)) :=
    mg.comp (measurable_const.prodMk (measurable_cut ha))
  have mn := P.mcount A ha ba
  have law := node_layer c g P ha ba h hk mg
  exact ⟨output_law b t _ _ mn md law,output_back b t _ _ mn md law⟩

end UniversalPoisson.Codes
