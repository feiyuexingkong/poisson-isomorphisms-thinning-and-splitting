module

public import ProductLaw

@[expose] public section

/-!
# Both directions commute pointwise with the prescribed action
-/

open MeasureTheory MeasurableSpace Set Filter Function TopologicalSpace Metric Bornology
open UniversalPoisson UniversalPoisson.Config FinitePoissonSplitting
open scoped ENNReal NNReal

noncomputable section
namespace Homogeneous
open IIDCloud
variable {E : Type*} [MetricSpace E] [MeasurableSpace E] {η : Measure E}
variable {S : Scene η} {F : FrameFamily S} {r : ℝ}

namespace Layout
variable (p : Layout F r) {X Y : Config E} {q y : E}
variable [BorelSpace E] [ProperSpace E] {A B : Config E} {z : E} {V : Set (Cloud E)}


variable {g : E ≃ᵢ E} (a : g ∈ S.moves)
include a

lemma active_move (X : Config E) (q : E) :
    g q ∈ (p.active (carry g X)).pts ↔ q ∈ (p.active X).pts := by
  rw [active,(p.live_stationary alone_meas).move _ a,carry_mem]

lemma fixed_move (X : Config E) (z : E) :
    g z ∈ p.fixed (carry g X) ↔ z ∈ p.fixed X := by
  constructor
  · intro h q hq hz
    exact h (g q) ((p.active_move a X _).mpr hq)
      ((p.hole_move a (p.active_selected hq).1.1 _).mpr hz)
  intro h y hy hz
  obtain ⟨q,rfl⟩ := g.surjective y
  rw [p.active_move a] at hy
  exact h _ hy ((p.hole_move a (p.active_selected hy).1.1 _).mp hz)

variable [η.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts η] [NullSingletonClass η]

lemma change_move {u v : E → ℝ} (e : ∀ q ∈ (p.active X).pts, v (g q) = u q) :
    p.changeAll (carry g X) v = carry g (p.changeAll X u) := by
  have b (q) (h : q ∈ (p.active X).pts) :
      p.locate (carry g X) v (g q) = g (p.locate X u q) := by
    rw [locate,e q h,p.chart_move a (p.active_selected h).1.1]
    rfl
  apply Config.ext
  ext z
  obtain ⟨x,rfl⟩ := g.surjective z
  rw [carry_mem]
  simp only [changeAll,mem_union,mem_inter_iff,carry_mem,p.fixed_move a]
  apply or_congr_right
  constructor
  · rintro ⟨q,hq,y⟩
    obtain ⟨k,rfl⟩ := g.surjective q
    rw [p.active_move a] at hq
    rw [b k hq] at y
    exact ⟨k,hq,g.injective y⟩
  rintro ⟨q,hq,rfl⟩
  exact ⟨g q,(p.active_move a X _).mpr hq,b q hq⟩

lemma seed_move (h : p.selected X q) :
    p.seed (carry g X) (g q) = p.seed X q := by rw [seed,seed,p.box_move a h]

variable [Nonempty E] {ν : Measure (Config E)} [IsProbabilityMeasure ν]
    {b : ℝ≥0} (Q : Poisson η b ν)
include Q

omit [η.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts η] [NullSingletonClass η] [Nonempty E] in
lemma law_move (h : p.selected X q) :
    p.lawAt ν (carry g X) (g q) = p.lawAt ν X q := by
  have mp := carry_preserving Q g (S.preserve g a)
  apply Subtype.ext
  have m : Measurable (p.view (carry g X,g q)) := by
    change Measurable (uncurry p.view ∘ Prod.mk (carry g X,g q))
    exact p.view_meas.comp measurable_prodMk_left
  change ν.map (p.view (carry g X,g q)) = ν.map (p.view (X,q))
  have k : p.view (carry g X,g q) ∘ carry g = p.view (X,q) := funext (p.view_move a h)
  rw [← k,← Measure.map_map m mp.measurable,mp.map_eq]

lemma unpack_move (h : p.selected X q) :
    p.unpack ν (carry g X) (g q) = p.unpack ν X q := by
  rw [unpack,unpack,p.law_move a Q h,p.seed_move a h]


theorem pack_move (X Y : Config E) :
    p.pack ν (carry g X,carry g Y) = carry g (p.pack ν (X,Y)) := by
  refine p.change_move a (u := p.combine ν X Y) (v := p.combine ν (carry g X) (carry g Y)) ?_
  intro q h
  have t := p.active_selected h
  have e : UniversalPoisson.Codes.shape ν p.view_meas (carry g X,g q) =
      UniversalPoisson.Codes.shape ν p.view_meas (X,q) := p.law_move a Q t
  simp only [combine,UniversalPoisson.Codes.put,e,p.view_move a t,p.seed_move a t]

theorem split_move (X : Config E) :
    p.split ν (carry g X) = Prod.map (carry g) (carry g) (p.split ν X) := by
  refine Prod.ext (p.change_move a (u := fun q => (p.unpack ν X q).2)
    (v := fun q => (p.unpack ν (carry g X) q).2)
    (fun _ h => congrArg Prod.snd (p.unpack_move a Q (p.active_selected h)))) ?_
  change p.extraProcess ν (carry g X) = carry g (p.extraProcess ν X)
  apply Config.ext
  ext z
  obtain ⟨y,rfl⟩ := g.surjective z
  rw [carry_mem]
  constructor
  · rintro ⟨q,hq,k⟩
    obtain ⟨x,rfl⟩ := g.surjective q
    rw [p.owner_move a alone_meas] at hq
    have h := p.owner_site hq
    simp only [p.chart_inv_move a h,p.unpack_move a Q h] at k
    exact ⟨x,hq,k⟩
  rintro ⟨q,hq,k⟩
  have h := p.owner_site hq
  exact ⟨g q,(p.owner_move a alone_meas).mpr hq,
    by simpa only [p.chart_inv_move a h,p.unpack_move a Q h] using k⟩


end Layout
end Homogeneous
