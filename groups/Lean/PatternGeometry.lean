module

public import PatternChoice

@[expose] public section

/-!
# A single isolated pattern determines its anchor
-/

open MeasureTheory MeasurableSpace Set Filter Function TopologicalSpace Metric Bornology
open UniversalPoisson UniversalPoisson.Config FinitePoissonSplitting
open scoped ENNReal NNReal

noncomputable section
namespace Homogeneous
open IIDCloud
variable {E : Type*} [MetricSpace E] [MeasurableSpace E] {η : Measure E}
variable {S : Scene η} {F : FrameFamily S} {r : ℝ}
namespace Pattern
open Layout
variable {p : Layout F r} (t : Pattern p)


lemma isolation {Y Q : Config E} {y : E} (hQ : Q ∈ F.family)
    (baseQ : Q.pts ⊆ t.base) (hy : y ∈ t.extra) (hY : Y.pts = insert y Q.pts) :
    p.selected Y (F.frame Q S.o) := by
  have n (q : E) (hq : q ∈ Q.pts) : near (F := F) Y q = Q := by
    ext z
    change z ∈ Y.pts ∧ z ∈ closedBall q F.u ↔ z ∈ Q.pts
    rw [hY,mem_insert_iff,mem_closedBall]
    refine ⟨?_,fun hz => ⟨Or.inr hz,F.small _ hQ z hz q hq⟩⟩
    rintro ⟨rfl|hz,hd⟩
    · exact False.elim ((p.u_lt_L.trans (t.far _ (baseQ hq) _ hy).1).not_ge hd)
    exact hz
  have yn : (near (F := F) Y y).pts = {y} := by
    ext z
    change z ∈ Y.pts ∧ z ∈ closedBall y F.u ↔ z ∈ ({y} : Set E)
    rw [hY,mem_insert_iff,mem_closedBall,mem_singleton_iff]
    refine ⟨?_,fun hz => ⟨Or.inl hz,by rw [hz,dist_self]; exact F.nonneg⟩⟩
    rintro ⟨hz|hz,hd⟩
    · exact hz
    rw [dist_comm] at hd
    exact False.elim ((p.u_lt_L.trans (t.far _ (baseQ hz) _ hy).1).not_ge hd)
  let q := F.frame Q S.o
  have hq : q ∈ Q.pts := F.origin _ hQ
  have hr : p.raw Y q := by
    refine ⟨by rwa [n _ hq],by unfold chart; rw [n _ hq],y,
      ⟨by rw [hY]; exact mem_insert y _,t.far _ (baseQ hq) y hy⟩,?_⟩
    rintro z ⟨hz,hd,_⟩
    rw [hY,mem_insert_iff] at hz
    exact hz.elim id fun hz =>
      False.elim ((p.u_lt_L.trans hd).not_ge (F.small _ hQ z hz q hq))
  refine ⟨⟨hr,?_⟩,?_⟩
  · intro z hz h _
    rw [hY,mem_insert_iff] at hz
    rcases hz with rfl|hz
    · have e := F.size _ h.1
      rw [yn,ncard_singleton] at e
      have := F.two
      omega
    have e := h.2.1
    unfold chart at e
    rw [n _ hz] at e
    exact e.symm
  intro z hz hd
  have far := p.guard_far hr hd
  rw [hY,mem_insert_iff] at hz
  rcases hz with rfl|hz
  · exact False.elim (far.not_ge (t.far _ (baseQ hq) _ hy).2)
  exact False.elim (far.not_ge ((F.small _ hQ _ hz _ hq).trans p.u_lt_R.le))

lemma force {X : Config E} (h : t.success X) :
    ∃ q ∈ (p.sites X).pts, dist q S.o ≤ t.d := by
  obtain ⟨hf,he,hb⟩ := h
  obtain ⟨y,hy⟩ := Set.ncard_eq_one.mp he
  have eq : (cut t.whole X).pts = insert y (cut t.base X).pts := by
    have e : (cut t.whole X).pts = X.pts ∩ (t.base ∪ t.extra) := by
      ext z
      refine ⟨fun hz => ⟨hz.1,?_⟩,fun hz => ⟨hz.1,hz.2.elim (t.base_sub ·) (t.extra_sub ·)⟩⟩
      by_contra a
      have b : z ∈ X.pts ∩ t.rest := ⟨hz.1,hz.2,a⟩
      exact (eq_empty_iff_forall_notMem.mp hb z) b
    rw [e,inter_union_distrib_left,hy,union_comm,singleton_union]
    rfl
  have a := F.origin _ hf
  have hd := mem_closedBall.mp a.2
  have b : y ∈ X.pts ∩ t.extra := by rw [hy]; exact mem_singleton y
  refine ⟨_,(p.is_site _ _).mpr ?_,hd⟩
  apply p.selected_of (X := cut t.whole X)
  · intro z hz
    exact and_iff_left (mem_closedBall.mpr
      ((dist_triangle z _ S.o).trans (add_le_add hz hd)))
  exact t.isolation hf inter_subset_right b.2 eq

end Pattern
end Homogeneous
