module

public import MarkedLift

@[expose] public section

/-!
# Exact errors on the ambient configuration space

The same marked split must attain all three equalities simultaneously
at all translates and levels. The two unmarked maps have deterministic
base-coset windows. The two marked maps are finitary together.
-/

open MeasureTheory MeasurableSpace Set Filter Function TopologicalSpace IIDCloud
open UniversalPoisson.Codes FinitePoissonSplitting
open scoped ENNReal Pointwise

noncomputable section
namespace PoissonGroups

open Marked Binary

namespace Tower
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] (U : Tower G) (η : Measure G)
  {μ : Measure (Config G)} {a b : ℝ}
  {F H : Config G → Config G} {A B : Config G → Config (G × ℝ)}

def Exact (μ : Measure (Config G)) (a b : ℝ)
    (A B : Config G → Config (G × ℝ)) (x : G) (k : ℕ) :=
  let v := η.real (U.box x k)
  let p := U.sizeBox x k
  risk μ (Config.cut p) (look p A) = Real.exp (-b * v) - Real.exp (-(a+b) * v) ∧
  risk μ (Config.cut p) (look p B) = Real.exp (-a * v) - Real.exp (-(a+b) * v) ∧
  risk μ (Config.cut p) (fun X => (look p A X,look p B X)) =
    Real.exp (-b * v) + Real.exp (-a * v) - 2 * Real.exp (-(a+b) * v)

structure Sharp (a b : ℝ) (F H : Config G → Config G)
    (A B : Config G → Config (G × ℝ)) : Prop where
  baseSplit : WindowSplit η a b U.base.H F H
  first : Covers A F
  second : Covers B H
  measA : Measurable A
  measB : Measurable B
  leftA : ∀ t : G, Commutes (t * ·) A
  leftB : ∀ t : G, Commutes (t * ·) B
  law : ∀ μ, Config.Poisson η (a+b) μ →
    Config.Poisson (η.prod unitLaw) a (μ.map A) ∧ Config.Poisson (η.prod unitLaw) b (μ.map B)
  finite : ∀ μ, Config.Poisson η (a+b) μ → Finitary μ A B
  exact : ∀ μ, Config.Poisson η (a+b) μ → ∀ x k, U.Exact η μ a b A B x k

variable [BorelSpace G] [η.IsHaarMeasure]

lemma volume_box (x : G) (k : ℕ) : η (U.box x k) = η (U.chain k).H := by
  have e : U.box x k = x • ((U.chain k).H : Set G) := by
    ext y
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨z.val,z.property,rfl⟩
    rintro ⟨z,hz,rfl⟩
    exact ⟨⟨z,hz⟩,rfl⟩
  rw [e,measure_smul]

lemma positive_box (x : G) (k : ℕ) : η (U.box x k) ≠ 0 := by
  rw [U.volume_box]
  exact ((U.chain k).pos η).ne'

omit [BorelSpace G] [IsTopologicalGroup G] in
lemma not_compact (hv : Tendsto (fun k => η.real (U.chain k).H) atTop atTop) :
    NoncompactSpace G := by
  refine ⟨fun hc => ?_⟩
  obtain ⟨k,hk⟩ := (hv.eventually (eventually_gt_atTop (η.real univ))).exists
  exact (not_lt.mpr (measureReal_mono (subset_univ _) hc.measure_lt_top.ne)) hk

variable [T2Space G] [SecondCountableTopology G] [WeaklyLocallyCompactSpace G]

lemma exact_of_answers (hnd : ¬ DiscreteTopology G) (ha : 0 < a) (hb : 0 < b)
    (p : WindowSplit η a b U.base.H F H)
    (s : Covers A F) (t : Covers B H) (ma : Measurable A) (mb : Measurable B)
    (hm : Config.Poisson η (a+b) μ)
    (la : Config.Poisson (η.prod unitLaw) a (μ.map A))
    (lb : Config.Poisson (η.prod unitLaw) b (μ.map B)) (x : G) (k : ℕ)
    (qa : Answers μ (Config.cut (U.sizeBox x k)) (look (U.sizeBox x k) A)
      (look (U.sizeBox x k) B) (look (U.sizeBox x k) A ∘ finiteConfig))
    (qb : Answers μ (Config.cut (U.sizeBox x k)) (look (U.sizeBox x k) B)
      (look (U.sizeBox x k) A) (look (U.sizeBox x k) B ∘ finiteConfig)) :
    U.Exact η μ a b A B x k := by
  have := group_standard G
  have := haar_diffuse η hnd
  have := hm.probability
  have mk := (U.compact_box x k).measurableSet
  have hp := U.positive_box η x k
  have hf := (U.compact_box x k).measure_lt_top (μ := η) |>.ne
  have := Config.inside_probability hp hf
  have r := window_law mk (U.sizeBox x k) hp hf ha hb hm s t p.part ma mb la lb
  simpa only [Exact,← add_mul,neg_mul] using r.attained
    ((look_meas mk _ ma).comp finiteConfig_meas)
    ((look_meas mk _ mb).comp finiteConfig_meas) qa qb

end Tower
end PoissonGroups
