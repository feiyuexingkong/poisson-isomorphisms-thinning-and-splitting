module

public import HomogeneousPair
public import LabelLaw

@[expose] public section

/-!
# Pointwise division of a marked thinning into arbitrarily many outputs
-/

open MeasureTheory MeasurableSpace Set Filter Function TopologicalSpace Metric Bornology
open UniversalPoisson UniversalPoisson.Config FinitePoissonSplitting
open scoped ENNReal NNReal

noncomputable section
namespace Homogeneous
open IIDCloud
variable {E : Type*} [MetricSpace E] [MeasurableSpace E] {η : Measure E}
open UniversalPoisson.Codes (unitLaw)
open PoissonGroups.Labels

variable {I : Type*} {w : I → ℝ≥0} {b : ℝ≥0}
  {S : Scene η} {Y : MarkedMap E} {μ : Measure (Config E)}


omit [MeasurableSpace E] in
lemma missing {B : Set E} (X : Config E) : X ∈ miss B ↔ ∀ y ∈ X.pts, y ∉ B := by
  simp [in_miss,eq_empty_iff_forall_notMem]

variable [ProperSpace E] [BorelSpace E]

lemma miss_all {B : Set E} (m : MeasurableSet B) : MeasurableSet (miss B) := by
  rw [← simple_avoid]
  exact toSimple_meas (PoissonGroups.Config.miss_all m)

lemma avoid_finite (P : Poisson η b μ) {B : Set E} (m : MeasurableSet B)
    (f : η B ≠ ∞) : μ (miss B) = ENNReal.ofReal (Real.exp (-(b:ℝ)*η.real B)) := by
  rw [← simple_avoid,← Measure.map_apply toSimple_meas (PoissonGroups.Config.miss_all m)]
  exact (simple_of_metric P).void_finite m f

namespace Painted

variable (h : Painted S Y) (d : Draw (fun i => w i) b)

def relabel (i : I) (X : Config E) : Config (E × ℝ) where
  pts := {p | ∃ u, (p.1,u) ∈ (Y X).pts ∧ d.label u = i ∧ d.mark u = p.2}
  locallyFinite B b := by
    refine Layout.project_finite (X.locallyFinite _ b.image_fst) ?_ ?_
    · rintro ⟨x,v⟩ ⟨⟨u,hu,_,_⟩,hz⟩
      exact ⟨h.sub X _ _ hu,⟨(x,v),hz,rfl⟩⟩
    rintro ⟨x,v⟩ ⟨y,v'⟩ ⟨⟨u,hu,_,e⟩,_⟩ ⟨⟨u',hu',_,e'⟩,_⟩ eq
    change x = y at eq
    subst y
    exact e.symm.trans ((congrArg d.mark (h.single X _ _ _ hu hu')).trans e')

omit [ProperSpace E] [BorelSpace E] in
lemma act_void (i : I) (U : Set (E × ℝ)) :
    h.relabel d i ⁻¹' miss U = Y ⁻¹' miss (d.pull i U) := by
  ext X
  rw [mem_preimage,missing,mem_preimage,missing]
  constructor
  · intro hx y hy e
    exact hx (y.1,d.mark y.2) ⟨y.2,hy,e.1,rfl⟩ e.2
  rintro hx ⟨z,v⟩ ⟨u,hu,hi,hv⟩ hy
  change d.mark u = v at hv
  subst v
  exact hx (z,u) hu ⟨hi,hy⟩

omit [ProperSpace E] [BorelSpace E] in
lemma divide (X : Config E) (z : E) :
    (present Y X z ↔ ∃ i, present (h.relabel d i) X z) ∧
      ∀ i j, present (h.relabel d i) X z → present (h.relabel d j) X z → i = j := by
  constructor
  · constructor
    · rintro ⟨u,hu⟩
      exact ⟨d.label u,d.mark u,u,hu,rfl,rfl⟩
    rintro ⟨i,v,u,hu,_,_⟩
    exact ⟨u,hu⟩
  rintro i j ⟨v,u,hu,hi,_⟩ ⟨v',u',hu',hj,_⟩
  exact hi.symm.trans ((congrArg d.label (h.single X _ _ _ hu hu')).trans hj)

theorem colored (i : I) : Painted S (h.relabel d i) := by
  constructor
  · apply measurable_generateFrom (s := generators (E × ℝ))
    rintro _ ⟨U,mu,_,rfl⟩
    rw [h.act_void]
    exact h.meas (miss_all (d.pull_meas i mu))
  · rintro X z v ⟨u,hu,_,_⟩
    exact h.sub X z u hu
  · rintro X z v v' ⟨u,hu,_,huv⟩ ⟨u',hu',_,huv'⟩
    exact huv.symm.trans ((congrArg d.mark (h.single X _ _ _ hu hu')).trans huv')
  intro g hg X z m
  simp only [relabel,mem_ofPred_eq,h.equiv g hg]

omit [ProperSpace E] [BorelSpace E] in
theorem respects (i : I) {x : E} {s : ℝ} {X X' : Config E}
    (he : agrees Y x s X X') : agrees (h.relabel d i) x s X X' := by
  intro z hz m
  simp only [relabel,mem_ofPred_eq,he z hz]

end Painted
end Homogeneous
