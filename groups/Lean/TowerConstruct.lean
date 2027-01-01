module

public import TowerSharp

@[expose] public section

/-!
# Turning adequate finite frames into one sharp marked factor

The chart changes are handled simultaneously with the translations.
All parameters of the count table concern the base block only.
-/

open MeasureTheory MeasurableSpace Set Filter Function TopologicalSpace IIDCloud
open UniversalPoisson.Codes FinitePoissonSplitting
open scoped ENNReal Pointwise

noncomputable section
namespace PoissonGroups

open Marked Binary

namespace Tower

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
  [WeaklyLocallyCompactSpace G] (U : Tower G) (η : Measure G) [η.IsHaarMeasure]
  {a b : ℝ} {m : ℕ} {J : Set (U.base.H ≃ᵐ U.base.H)}
  [StandardBorelSpace U.base.H] [IsProbabilityMeasure (U.base.normalized η)]

lemma read_input (hnd : ¬ DiscreteTopology G) (ha : 0 < a) (hb : 0 < b)
    {μ : Measure (Config G)} (hm : Config.Poisson η (a+b) μ) :
    MeasurePreserving U.base.unroll μ
      (clouds U.Site (U.base.normalized η)
        (add_pos (mul_pos ha (U.base.volume_pos η)) (mul_pos hb (U.base.volume_pos η)))) := by
  refine ⟨U.base.unroll_meas,?_⟩
  have e := (U.base.unroll_mp η hnd (add_pos ha hb) hm).map_eq
  rw [add_mul] at e
  exact e

lemma law_mark (hnd : ¬ DiscreteTopology G) (ha : 0 < a) (hb : 0 < b)
    {μ : Measure (Config G)} (hm : Config.Poisson η (a+b) μ)
    {A : Coloring U.Site U.base.H} {c : ℝ} (hc : 0 < c)
    (p : MeasurePreserving A
      (clouds U.Site (U.base.normalized η)
        (add_pos (mul_pos ha (U.base.volume_pos η)) (mul_pos hb (U.base.volume_pos η))))
      (clouds U.Site ((U.base.normalized η).prod unitLaw) (mul_pos hc (U.base.volume_pos η)))) :
    Config.Poisson (η.prod unitLaw) c (μ.map (U.base.joinMarks A)) := by
  have e := p.comp (U.read_input η hnd ha hb hm)
  rw [Block.joinMarks,← Measure.map_map U.base.sew_meas e.measurable,e.map_eq]
  exact U.base.sew_poisson η hnd hc

theorem construct (hnd : ¬ DiscreteTopology G) (ha : 0 < a) (hb : 0 < b)
    (grow : Tendsto (fun k => η.real (U.chain k).H) atTop atTop)
    (K : Frames U.Site U.base.H m) (q : AdequateFrames (U.base.normalized η) K)
    (sub : lefts U.base.H ⊆ J)
    (mp : ∀ g ∈ J, MeasurePreserving g (U.base.normalized η) (U.base.normalized η))
    (codes : ∀ n, m < n → Nonempty (OrderCode (U.base.normalized η) J n))
    (hm : 2 ≤ m) (plan : CountPlan (a * η.real U.base.H) (b * η.real U.base.H) m)
    (tr : ∀ t, Preserves U.nest K J (U.translation t).perm (U.translation t).coord) :
    ∃ F H A B, U.Sharp η a b F H A B ∧
      ∀ T, ∀ h : U.Motion T, Preserves U.nest K J h.perm h.coord → Commutes T A ∧ Commutes T B := by
  have := U.not_compact η grow
  have := U.base.infinite_index
  have := U.base.countable_index
  have := U.base.diffuse η hnd
  let : MeasurableSpace U.Site := ⊤
  let : MeasurableSingletonClass U.Site := ⟨fun _ => trivial⟩
  have c := mul_pos ha (U.base.volume_pos η)
  have d := mul_pos hb (U.base.volume_pos η)
  obtain ⟨F,H,p,⟨R,h⟩,D,k⟩ := prepared_split _ mp codes hm c d plan
  let A := color U.nest K (U.base.normalized η) R
  let B := color U.nest K (U.base.normalized η) D
  have v := hierarchy_of_details U.nest K q c d p h k
  have s := restrict_split p sub
  have base := U.base.lift_split η hnd ha hb s
  have u := U.base.join_covers v.first (color_unique _ _ _ _) s.left
  have w := U.base.join_covers v.second (color_unique _ _ _ _) s.right
  have ma := U.base.join_meas v.left.measurable
  have mb := U.base.join_meas v.right.measurable
  have act (T) (r : U.Motion T) (he : Preserves U.nest K J r.perm r.coord) :
      Commutes T (U.base.joinMarks A) ∧ Commutes T (U.base.joinMarks B) :=
    ⟨r.commutes he (color_equiv _ _ h mp),r.commutes he (color_equiv _ _ k mp)⟩
  have laws (μ) (hx : Config.Poisson η (a+b) μ) :=
    And.intro (U.law_mark η hnd ha hb hx ha v.left) (U.law_mark η hnd ha hb hx hb v.right)
  refine ⟨_,_,_,_,⟨base,u,w,ma,mb,fun t => (act _ _ (tr t)).1,fun t => (act _ _ (tr t)).2,
    laws,?_,?_⟩,act⟩
  · intro μ hx
    exact U.base.join_finitary ((U.read_input η hnd ha hb hx).quasiMeasurePreserving.ae v.finitary)
  intro μ hx x j
  exact U.exact_of_answers η hnd ha hb base u w ma mb hx (laws μ hx).1 (laws μ hx).2 x j
    (U.answers x j v.part v.hereA)
    (U.answers x j (fun X i => swap_part (v.part X i)) v.hereB)

end Tower
end PoissonGroups
