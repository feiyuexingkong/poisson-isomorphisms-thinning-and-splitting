module

public import FiniteWindows

@[expose] public section

/-!
# The three universal lower bounds on every finite-volume Borel observation
-/

open MeasureTheory MeasurableSpace Set Filter Function TopologicalSpace IIDCloud
open FinitePoissonSplitting UniversalPoisson.Codes
open scoped ENNReal Topology

noncomputable section
namespace PoissonGroups

variable {S : Type*} [TopologicalSpace S] {K : Set S}

namespace Marked

def seen (K : Set S) (Y : Config (S × ℝ)) := Config.finiteWindow (band K) Y
def hasMark (Y : Config (S × ℝ)) (z : S) := ∃ u ∈ Icc (0:ℝ) 1, (z,u) ∈ Y.pts

lemma seen_erased {Y : Config (S × ℝ)} (h : (Y.pts ∩ band K).Finite) (z : S) :
    z ∈ (erase (seen K Y)).pts ↔ hasMark Y z ∧ z ∈ K := by
  rw [mem_erase]
  constructor
  · rintro ⟨⟨x,u⟩,hx,rfl⟩
    obtain ⟨hy,hz,hu⟩ := (Config.mem_finiteWindow h _).mp hx
    exact ⟨⟨u,hu,hy⟩,hz⟩
  rintro ⟨⟨u,hu,hy⟩,hz⟩
  exact ⟨(z,u),(Config.mem_finiteWindow h _).mpr ⟨hy,hz,hu⟩,rfl⟩

variable [SigmaCompactSpace S] [MeasurableSpace S] [T2Space S] [BorelSpace S]
    [StandardBorelSpace S] [SecondCountableTopology S] {Ω : Type*} [MeasurableSpace Ω]
    {η : Measure S} [SFinite η] [NullSingletonClass η] {a b : ℝ} {μ : Measure Ω}
    {X : Ω → Config S} {A B : Ω → Config (S × ℝ)}

omit [NullSingletonClass η] in
lemma observe (m : MeasurableSet K) (p : η K ≠ 0) (f : η K ≠ ∞)
    (ha : 0 < a) (ma : Measurable A)
    (l : Config.Poisson (η.prod unitLaw) a (μ.map A)) :
    MeasurePreserving (seen K ∘ A) μ (process ((Config.inside η K).prod unitLaw)
      (a * η.real K)) ∧ ∀ᵐ w ∂μ, ((A w).pts ∩ band K).Finite := by
  have h : MeasurableSet (band K) := m.prod measurableSet_Icc
  have hf : (η.prod unitLaw) (band K) ≠ ∞ := by rwa [volume_band]
  have hp : (η.prod unitLaw) (band K) ≠ 0 := by rwa [volume_band]
  have mp := l.restriction_finite ha.le h hp hf
  rw [inside_band,measureReal_def,volume_band] at mp
  exact ⟨mp.comp ⟨ma,rfl⟩,ae_of_ae_map ma.aemeasurable (l.finite_window h hf)⟩

/-- No boundedness, independence of the two outputs, or equivariance
is required. An arbitrary coupling on a common probability space is allowed. -/
theorem lower_finite [IsProbabilityMeasure μ]
    (m : MeasurableSet K) (p : η K ≠ 0) (f : η K ≠ ∞)
    (ha : 0 < a) (hb : 0 < b)
    (mx : Measurable X) (ma : Measurable A) (mb : Measurable B)
    (lx : Config.Poisson η (a+b) (μ.map X))
    (la : Config.Poisson (η.prod unitLaw) a (μ.map A))
    (lb : Config.Poisson (η.prod unitLaw) b (μ.map B))
    (split : ∀ᵐ w ∂μ, ∀ z : S, (z ∈ (X w).pts ↔ hasMark (A w) z ∨ hasMark (B w) z) ∧
      (hasMark (A w) z → ¬ hasMark (B w) z)) :
    let v := η.real K
    let C := Config.finiteWindow K ∘ X
    let Y := seen K ∘ A
    let Z := seen K ∘ B
    Real.exp (-b*v) - Real.exp (-(a+b)*v) ≤ risk μ C Y ∧
    Real.exp (-a*v) - Real.exp (-(a+b)*v) ≤ risk μ C Z ∧
    Real.exp (-b*v) + Real.exp (-a*v) - 2 * Real.exp (-(a+b)*v) ≤
      risk μ C (fun w => (Y w,Z w)) := by
  have := Config.inside_probability p f
  have mp := (lx.restriction_finite (add_pos ha hb).le m p f).comp
    (show MeasurePreserving X μ (μ.map X) from ⟨mx,rfl⟩)
  rw [add_mul] at mp
  obtain ⟨ml,fl⟩ := observe m p f ha ma la
  obtain ⟨mr,fr⟩ := observe m p f hb mb lb
  have law : WindowLaw μ (Config.inside η K) unitLaw (a * η.real K) (b * η.real K)
      (Config.finiteWindow K ∘ X) (seen K ∘ A) (seen K ∘ B) := by
    refine ⟨mp,ml,mr,?_⟩
    filter_upwards [split,fl,fr,ae_of_ae_map mx.aemeasurable (lx.finite_window m f)]
      with w h l r u
    intro z
    simp only [comp_apply,Config.mem_finiteWindow u,seen_erased l,seen_erased r]
    have hz := h z
    tauto
  simpa only [neg_mul,add_mul] using law.lower_bounds

end Marked
end PoissonGroups
