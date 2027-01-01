module

public import PackCells
public import IsoTools

@[expose] public section

/-!
# Unpacking without knowing the law of the partition

One inverse works for every distribution of the cell descriptors.
The only process law used by the decoder is the chosen target.
-/
open MeasureTheory Set Function ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
namespace UniversalPoisson.Tree.Observations
open Config Codes Forest

variable {E T I H Z : Type*} [MetricSpace E] [MeasurableSpace E]
    [MeasurableSpace T] [MeasurableSpace H] [MeasurableSpace Z]
    [StandardBorelSpace Z] [Nonempty Z] {μ : Measure (Config E)}
    [IsProbabilityMeasure μ] {A : T → Set E} (o : Observations E T Z A)
    [Countable I] [StandardBorelSpace E] [SecondCountableTopology E]
    [OpensMeasurableSpace E] [Nonempty E] {η : Measure E} {r : ℝ≥0}

theorem unpacking (P : Poisson η r μ) {k : H → I → T} (mk : Measurable k) :
    ∃ G : H × (I → ℝ) → Config E × (I → ℝ), Measurable G ∧
      ∀ w, Partition μ A (k w) →
        ∀ᵐ z ∂μ.prod (seeds I), G (w,o.collect μ (k w) z) = z := by
  have : Nonempty (Config E) := ⟨ofCloud ∅⟩
  let K := Kernel.const H (μ.prod (seeds I))
  obtain ⟨G,m,h⟩ := parameter_inverse K (o.collect_meas (μ := μ) mk)
  exact ⟨G,m,fun w hw => h w (o.pack_iso P hw).inverse⟩

theorem same_unpack [StandardBorelSpace H] (P : Poisson η r μ)
    {k : H → I → T} (mk : Measurable k) :
    ∃ U : H × (I → ℝ) → H × Config E × (I → ℝ), Measurable U ∧
      ∀ ν : Measure H, IsProbabilityMeasure ν →
      (∀ᵐ w ∂ν, Partition μ A (k w)) →
      IsoAt (ν.prod (seeds I)) (ν.prod (μ.prod (seeds I))) U ∧
      ∀ᵐ p ∂ν.prod (μ.prod (seeds I)),
        U (p.1,o.collect μ (k p.1) p.2) = p := by
  obtain ⟨G,m,h⟩ := o.unpacking P mk
  have mu : Measurable (keepFirst G) := measurable_fst.prodMk m
  refine ⟨keepFirst G,mu,?_⟩
  intro ν hν hv
  let F := fun p : H × Config E × (I → ℝ) => o.collect μ (k p.1) p.2
  have a : ∀ᵐ p ∂ν.prod (μ.prod (seeds I)), keepFirst G (keepFirst F p) = p := by
    have mf : Measurable (keepFirst F) := measurable_fst.prodMk (o.collect_meas (μ := μ) mk)
    suffices ∀ᵐ p ∂ν.prod (μ.prod (seeds I)), G (keepFirst F p) = p.2 from
      this.mono fun _ he => Prod.ext rfl he
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (m.comp mf) measurable_snd)).mpr
    exact hv.mono fun w hw => h w hw
  exact ⟨(o.random_pack P mk hv).reverse_of_left mu a,a⟩

end UniversalPoisson.Tree.Observations
