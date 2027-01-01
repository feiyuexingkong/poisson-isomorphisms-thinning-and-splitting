module

public import PatternLaw
public import VolumePack

@[expose] public section

/-!
# Spatially homogeneous local tests
-/

open MeasureTheory MeasurableSpace Set Filter Function TopologicalSpace Metric Bornology
open UniversalPoisson UniversalPoisson.Config FinitePoissonSplitting
open scoped ENNReal NNReal

noncomputable section
namespace Homogeneous
open IIDCloud
variable {E : Type*} [MetricSpace E] [MeasurableSpace E] {η : Measure E}
variable {S : Scene η}


/-- The site set can also be a further, locally tested thinning
of the full collection of protected balls. -/
structure StationarySites (S : Scene η) (f : Config E → Config E) (R : ℝ) : Prop where
  hr : 0 < R
  meas : Measurable f
  move : ∀ g ∈ S.moves, ∀ X, f (carry g X) = carry g (f X)
  local_test : ∀ {X Y q}, Agree q R X Y → (q ∈ (f X).pts ↔ q ∈ (f Y).pts)

namespace StationarySites
variable {f : Config E → Config E} {R : ℝ} (h : StationarySites S f R)

def emptyAt (f : Config E → Config E) (d : ℝ) (x : E) :=
  f ⁻¹' miss (closedBall x d)

def multiple (f : Config E → Config E) (d : ℝ) (T : Finset E) :=
  ⋂ x ∈ T, emptyAt f d x

omit [MeasurableSpace E] in
lemma empty_iff {d : ℝ} {x : E} {X : Config E} :
    X ∈ emptyAt f d x ↔ ∀ y ∈ (f X).pts, d < dist y x := by
  simp [emptyAt,in_miss,eq_empty_iff_forall_notMem]

include h

lemma localized {z : E} {d : ℝ} {A : Set E} (b : closedBall z (R+d) ⊆ A) (X : Config E) :
    cut A X ∈ emptyAt f d z ↔ X ∈ emptyAt f d z := by
  rw [empty_iff,empty_iff]
  have e (y : E) (hy : dist y z ≤ d) : y ∈ (f (cut A X)).pts ↔ y ∈ (f X).pts :=
    h.local_test fun x hx => and_iff_left (b (mem_closedBall.mpr
      ((dist_triangle x y z).trans (add_le_add hx hy))))
  constructor
  · intro a y hy
    by_contra! no
    exact no.not_gt (a y ((e y no).mpr hy))
  intro a y hy
  by_contra! no
  exact no.not_gt (a y ((e y no).mp hy))

variable [BorelSpace E] [ProperSpace E]
    {a : ℝ≥0} {μ : Measure (Config E)} (P : Poisson η a μ)

omit [ProperSpace E] in
lemma measurable_empty (d : ℝ) (x : E) : MeasurableSet (emptyAt f d x) :=
  h.meas (measurable_miss measurableSet_closedBall isBounded_closedBall)

include P

lemma empty_prob (d : ℝ) (x : E) : μ (emptyAt f d x) = μ (emptyAt f d S.o) := by
  obtain ⟨g,hg,rfl⟩ := S.trans x
  have e : carry g ⁻¹' emptyAt f d (g S.o) = emptyAt f d S.o := by
    ext X
    rw [mem_preimage,empty_iff,empty_iff,h.move _ hg]
    refine ⟨fun m y hy => ?_,fun m y hy => ?_⟩
    · simpa only [g.isometry.dist_eq] using m (g y) ((carry_mem _ _ _).mpr hy)
    obtain ⟨z,rfl⟩ := g.surjective y
    rw [g.isometry.dist_eq]
    exact m _ ((carry_mem _ _ _).mp hy)
  rw [← (carry_preserving P _ (S.preserve _ hg)).measure_preimage
    (h.measurable_empty d (g S.o)).nullMeasurableSet,e]

lemma trials {d : ℝ} {T : Finset E} (p : Scene.pack (R+d) T) :
    μ (multiple f d T) = μ (emptyAt f d S.o) ^ T.card := by
  classical
  have := P.prob
  induction T using Finset.induction_on with
  | empty => simp [multiple]
  | @insert x T hx ih =>
    rw [Scene.pack,Finset.coe_insert,Set.pairwiseDisjoint_insert] at p
    have dis : Disjoint (closedBall x (R+d)) (Scene.cover (R+d) T) := by
      apply Set.disjoint_left.mpr
      intro z hz hm
      obtain ⟨y,hy,he⟩ := mem_iUnion₂.mp hm
      exact Set.disjoint_left.mp (p.2 y hy (by rintro rfl; exact hx hy)) hz he
    have m1 : MeasurableSet (Scene.cover (R+d) T) :=
      MeasurableSet.biUnion T.countable_toSet (fun _ _ => measurableSet_closedBall)
    have m2 : MeasurableSet (multiple f d T) :=
      MeasurableSet.biInter T.countable_toSet (fun y _ => h.measurable_empty d y)
    have loc (X : Config E) :
        cut (Scene.cover (R+d) T) X ∈ multiple f d T ↔ X ∈ multiple f d T := by
      simp only [multiple,mem_iInter]
      refine forall_congr' fun y => forall_congr' fun hy => ?_
      exact h.localized (fun _ hz => mem_iUnion₂.mpr ⟨y,hy,hz⟩) X
    have eq : multiple f d (insert x T) = emptyAt f d x ∩ multiple f d T := by
      ext z
      simp [multiple]
    rw [eq,localized_product P measurableSet_closedBall m1 dis (h.measurable_empty _ _) m2
      (h.localized Subset.rfl) loc,ih p.1,h.empty_prob P,Finset.card_insert_of_notMem hx,pow_succ']
    
lemma trials_real {d : ℝ} {T : Finset E} (p : Scene.pack (R+d) T) :
    μ.real (multiple f d T) = μ.real (emptyAt f d S.o) ^ T.card := by
  rw [measureReal_def,h.trials P p,ENNReal.toReal_pow]
  rfl

end StationarySites
end Homogeneous
