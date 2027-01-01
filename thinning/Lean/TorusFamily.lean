module

public import LabelPairs
public import PairTest

@[expose] public section

/-!
# The labelled components of a coordinate action

The interface separates the geometry of angular differences from the
finite allocation. TorusRigid constructs every field from nonempty
coordinate sets and strictly positive weights.
-/
open MeasureTheory Set Filter IIDCloud
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Tori

structure Family (I S : Type*) [Fintype I] [MeasurableSpace S] where
  w : I → ℝ
  pos : ∀ i, 0 < w i
  total : ∑ i, w i = 1
  label : S → I
  fibre : ∀ i, MeasurableSet {x | label x = i}
  comp : I → Measure S
  prob : ∀ i, IsProbabilityMeasure (comp i)
  support : ∀ i, ∀ᵐ x ∂comp i, label x = i
  G : Set (S ≃ᵐ S)
  stable : ∀ g ∈ G, ∀ x, label (g x) = label x
  preserves : ∀ g ∈ G, ∀ i, MeasurePreserving g (comp i) (comp i)
  edge : I → I → Prop
  symm : ∀ {i j}, edge i j → edge j i
  irrefl : ∀ i, ¬ edge i i
  orbit : ∀ x y x' y', edge (label x) (label y) → label x' = label x → label y' = label y →
    ∃ g ∈ G, g x = x' ∧ g y = y'
  angle : S × S → ℝ
  measurable : Measurable angle
  invariant : ∀ g ∈ G, ∀ x y, angle (g x,g y) = angle (x,y)
  opposite : ∀ x y, ¬edge (label x) (label y) → 1 ≤ angle (x,y) + angle (y,x)
  uniform : ∀ x j, ¬edge (label x) j → ∀ t ∈ Icc (0:ℝ) 1,
    (comp j).real {y | angle (x,y) < t} = t
  diffuse : ∀ x j, ¬edge (label x) j → ∀ t : ℝ, ∀ᵐ y ∂comp j, angle (x,y) ≠ t

namespace Family
variable {I S : Type*} [Fintype I] [MeasurableSpace S] (F : Family I S)

def law := Label.mix F.w F.comp

instance comp_prob (i : I) : IsProbabilityMeasure (F.comp i) := F.prob i

lemma weights : Label.Weights F.w := by
  have h := hasSum_fintype F.w
  rw [F.total] at h
  exact ⟨fun i => (F.pos i).le,h⟩

instance comp_diffuse (i : I) : NullSingletonClass (F.comp i) where
  measure_singleton y := by
    obtain ⟨x,hx⟩ := (F.support i).exists
    have e : ¬ F.edge (F.label x) i := by rw [hx]; exact F.irrefl _
    have a := F.diffuse x i e (F.angle (x,y))
    simp only [ae_iff,not_not] at a
    exact measure_mono_null (singleton_subset_iff.mpr rfl) a

instance law_probability : IsProbabilityMeasure F.law := Label.mix_probability F.weights
instance law_diffuse : NullSingletonClass F.law := Label.mix_diffuse _

lemma law_preserving : ∀ g ∈ F.G, MeasurePreserving g F.law F.law :=
  fun g h => Label.mix_preserving g.measurable (F.preserves g h) _

lemma law_real {A : Set S} (m : MeasurableSet A) :
    F.law.real A = ∑ i, F.w i * (F.comp i).real A := by
  rw [law,Label.mix_real F.weights m,tsum_fintype]

lemma pair_real {A : Set (S × S)} (m : MeasurableSet A) :
    (F.law.prod F.law).real A =
      ∑ i, ∑ j, F.w i * F.w j * ((F.comp i).prod (F.comp j)).real A := by
  rw [law,Label.mix_pair_real F.weights m]
  simp only [tsum_fintype]

lemma label_exists (i : I) : ∃ x, F.label x = i := (F.support i).exists

lemma edge_ne {i j : I} (h : F.edge i j) : i ≠ j := fun e => F.irrefl j (e ▸ h)

lemma edge_iff (i j : I) : F.edge i j ↔ F.edge j i := ⟨F.symm,F.symm⟩

lemma pair_support (i j : I) :
    ∀ᵐ p ∂(F.comp i).prod (F.comp j), F.label p.1 = i ∧ F.label p.2 = j := by
  have h := measurePreserving_fst (μ := F.comp i) (ν := F.comp j)
  have k := measurePreserving_snd (μ := F.comp i) (ν := F.comp j)
  exact (h.quasiMeasurePreserving.ae (F.support i)).and (k.quasiMeasurePreserving.ae (F.support j))

lemma fibre_mass (i : I) : F.law.real {x | F.label x = i} = F.w i := by
  rw [F.law_real (F.fibre i)]
  have e (j : I) : (F.comp j).real {x | F.label x = i} = if j = i then 1 else 0 := by
    have h : {x | F.label x = i} =ᵐ[F.comp j] { _x : S | j = i} := by
      filter_upwards [F.support j] with x hx
      simp [hx]
    rw [measureReal_congr h]
    by_cases k : j = i <;> simp [k,Measure.real]
  simp [e,mul_ite]

end Family
end Tori
end EquivariantThinning
