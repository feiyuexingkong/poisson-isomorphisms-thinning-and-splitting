module

public import CenterReading

@[expose] public section

/-! # Simultaneous locality of both outputs of the product isomorphism -/
open Set Function Metric MeasureTheory Filter Bornology
open scoped NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Local
open Config Sites Clusters Levels Frames Codes UniversalPoisson.Tree UniversalPoisson.Tree.Forest

variable {d : ℕ} [NeZero d] {r b : ℝ≥0} {μ ν : Measure (Process d)}

open Voronoi

variable {g : Space d ≃ᵢ Space d} {x x' y y' a a' : Process d} {c z : Space d}
  {B R T : ℝ}

variable [IsProbabilityMeasure ν]
variable (Q : Poisson volume b ν) (p : ProductStep ν x a y) (q : ProductStep ν x' a' y')
include Q p q


theorem ProductStep.inside_ball (m : Match g R x x') (l : B+1 ≤ T) (v : T+49 ≤ R)
    (cover : ∀ z : Space d, dist z 0 ≤ B → ∃ u ∈ (centers x).pts, dist z u + B ≤ T)
    (cert : ∀ c ∈ (centers x).pts, dist c 0 ≤ T →
      ∃ b, 0 < b ∧ Certified (centers x).pts c b ∧ 2*b + dist c 0 + 48 ≤ R) :
    Match g B a a' ∧ Match g B y y' := by
  have s : Match g T (centers x) (centers x') := m.sites (by linarith)
  constructor
  · apply p.toRewrite.matched q.toRewrite (m.shrink (by linarith))
    intro c hc t
    obtain ⟨_,hb,w,h⟩ := cert c hc (t.trans l)
    exact (ProductStep.atCenter Q p q m hc h hb w).1
  intro z hz
  obtain ⟨u,hu,k⟩ := cover z hz
  have f (c : Space d) (a : dist z c ≤ dist z u) : dist c 0 ≤ T := by
    linarith [dist_triangle c z 0,dist_comm c z]
  constructor
  · intro w
    obtain ⟨c,hc,t⟩ := p.covers z w
    have h : dist c 0 ≤ T := f c (by
      by_cases e : u = c
      · rw [e]
      exact ((mem_cell.mp t) u hu e).le)
    obtain ⟨_,hb,b',l'⟩ := cert c hc h
    exact ((ProductStep.atCenter Q p q m hc l' hb b').2.2 z t).mp w
  intro w
  obtain ⟨c,hc,t⟩ := q.covers (g z) w
  obtain ⟨c,rfl⟩ := g.surjective c
  have h : dist c 0 ≤ T := f c (by
    by_cases e : u = c
    · rw [e]
    have d' := (mem_cell.mp t) (g u) ((s u (f u le_rfl)).mp hu) (g.injective.ne e)
    rw [g.isometry.dist_eq,g.isometry.dist_eq] at d'
    exact d'.le)
  have n := (s c h).mpr hc
  obtain ⟨_,hb,b',l'⟩ := cert c n h
  obtain ⟨_,e,o⟩ := ProductStep.atCenter Q p q m n l' hb b'
  have a : z ∈ cell (centers x) c := by rw [← e]; exact t
  exact (o z a).mpr w

omit q in
theorem ProductStep.locality (B : ℝ) (hb : 0 ≤ B) :
    ∃ R, ∀ (g : Space d ≃ᵢ Space d) {x' a' y' : Process d},
      ProductStep ν x' a' y' → Match g R x x' → Match g B a a' ∧ Match g B y y' := by
  obtain ⟨u,hu⟩ := Set.Infinite.nonempty p.ample.1
  let T := 2*B + 1 + dist u 0
  have f := (centers x).locallyFinite (closedBall 0 T) isBounded_closedBall
  choose b hb' ht using p.ample.2
  obtain ⟨L,hL⟩ := (f.image (fun c => 2*b c + dist c 0 + 48)).bddAbove
  refine ⟨max (T+49) L,fun g _ _ _ q m =>
    ProductStep.inside_ball Q p q m (T := T) ?_ (le_max_left _ _) ?_ ?_⟩
  · unfold T
    linarith [dist_nonneg (x := u) (y := 0)]
  · intro z hz
    refine ⟨u,hu,?_⟩
    unfold T
    linarith [dist_triangle z 0 u,dist_comm u 0]
  intro c hc k
  exact ⟨b c,hb' c,ht c,le_max_of_le_right (hL ⟨c,⟨hc,mem_closedBall.mpr k⟩,rfl⟩)⟩

end UniversalPoisson.Local
