module

public import CountWindows

@[expose] public section

/-!
# Extending mixing from a generating π-system

A disjoint union is handled by dominated convergence for counting
measure with the probabilities of the component events as bounds.
-/

open MeasureTheory MeasurableSpace Set Filter Function TopologicalSpace
open scoped ENNReal Topology

noncomputable section
namespace PoissonGroups
namespace Mixing

variable {S : Type*} [MeasurableSpace S] {μ : Measure S} [IsProbabilityMeasure μ]

lemma disjoint_integral (μ : Measure S) [IsProbabilityMeasure μ] {f : ℕ → Set S}
    (sep : Pairwise (Disjoint on f)) (mf : ∀ i, MeasurableSet (f i)) :
    Integrable (fun i => μ.real (f i)) Measure.count ∧
      (∫ i, μ.real (f i) ∂Measure.count) = μ.real (⋃ i, f i) := by
  have ne : ∑' i, μ (f i) ≠ ∞ := by
    rw [← measure_iUnion sep mf]
    exact measure_ne_top _ _
  have ig : Integrable (fun i => μ.real (f i)) Measure.count :=
    integrable_count_iff.mpr (ENNReal.summable_toReal ne).norm
  refine ⟨ig,?_⟩
  rw [integral_countable ig]
  simp only [measureReal_def,Measure.count_singleton,ENNReal.toReal_one,one_smul,
    measure_iUnion sep mf]
  exact (ENNReal.tsum_toReal_eq (fun i => measure_ne_top _ _)).symm

variable {V : ℕ → Set S} {p : ℝ}

def Test (μ : Measure S) (V : ℕ → Set S) (p : ℝ) (D : Set S) :=
  Tendsto (fun n => μ.real (D ∩ V n)) atTop (𝓝 (μ.real D * p))

lemma combine (mv : ∀ n, MeasurableSet (V n)) {f : ℕ → Set S}
    (sep : Pairwise (Disjoint on f)) (mf : ∀ i, MeasurableSet (f i))
    (tests : ∀ i, Test μ V p (f i)) : Test μ V p (⋃ i, f i) := by
  obtain ⟨ig,eq⟩ := disjoint_integral μ sep mf
  let F (n i : ℕ) := μ.real (f i ∩ V n)
  have rhs (n) : (∫ i, F n i ∂Measure.count) = μ.real ((⋃ i, f i) ∩ V n) := by
    rw [iUnion_inter]
    exact (disjoint_integral μ (f := fun i => f i ∩ V n)
      (fun _ _ h => (sep h).mono inter_subset_left inter_subset_left)
      (fun i => (mf i).inter (mv n))).2
  have bn (n) : ∀ᵐ i ∂Measure.count, ‖F n i‖ ≤ μ.real (f i) := by
    filter_upwards with i
    rw [Real.norm_of_nonneg (show 0 ≤ F n i from measureReal_nonneg)]
    exact measureReal_mono inter_subset_left
  have lim := tendsto_integral_of_dominated_convergence (F := F)
    (f := fun i => μ.real (f i) * p) (fun i => μ.real (f i))
    (fun n => (measurable_of_countable (F n)).aestronglyMeasurable)
    ig bn (ae_of_all _ tests)
  simp_rw [rhs,integral_mul_const,eq] at lim
  exact lim

lemma extend {gen : Set (Set S)} (generated : ‹MeasurableSpace S› = MeasurableSpace.generateFrom gen)
    (pi : IsPiSystem gen) (mv : ∀ n, MeasurableSet (V n)) (cp : ∀ n, μ.real (V n) = p)
    (basic : ∀ U ∈ gen, Test μ V p U) {D : Set S} (md : MeasurableSet D) :
    Test μ V p D := by
  refine induction_on_inter (C := fun D _ => Test μ V p D) generated pi ?_ basic ?_
    (fun _ => combine mv) D md
  · simp [Test]
  intro A ma h
  have e (n) : μ.real (Aᶜ ∩ V n) = p - μ.real (A ∩ V n) := by
    rw [show Aᶜ ∩ V n = V n \ (A ∩ V n) by grind,
      measureReal_sdiff inter_subset_right (ma.inter (mv n)),cp]
  unfold Test
  simp_rw [e]
  rw [probReal_compl_eq_one_sub ma,sub_mul,one_mul]
  exact tendsto_const_nhds.sub h

end Mixing
end PoissonGroups
