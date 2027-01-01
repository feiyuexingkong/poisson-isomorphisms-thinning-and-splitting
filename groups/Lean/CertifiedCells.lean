module

public import Coverage

@[expose] public section

/-!
# Certifying all cells relevant to an output window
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

variable {s t : ℝ}

def Lens (X Y : Config E) (s t : ℝ) :=
  p.Covered X t ∧ s ≤ 5*t ∧ Agree S.o (s+4*t) X Y

namespace Lens

variable {p : Layout F r} (h : p.Lens X Y s t)
include h


omit [BorelSpace E] [ProperSpace E] in
lemma wide : 0 < t := by linarith [h.1.big]

omit [BorelSpace E] [ProperSpace E] in
lemma local_eq (k : dist q S.o ≤ s+3*t) : Agree q p.span X Y :=
  h.2.2.within (by linarith [h.1.span_le])

lemma same_active (k : dist q S.o ≤ s+3*t) :
    q ∈ (p.active X).pts ↔ q ∈ (p.active Y).pts :=
  (p.live_stationary alone_meas).local_test (h.local_eq k)

omit [BorelSpace E] [ProperSpace E] in
lemma near_frame (k : dist q S.o ≤ s+t) :
    chart (F := F) X q = chart (F := F) Y q :=
  p.chart_agree (p.small_range (h.local_eq (by linarith [h.wide])))

omit [BorelSpace E] [ProperSpace E] in
lemma near_hole (k : dist q S.o ≤ s+t) : p.hole X q = p.hole Y q := by
  rw [← p.region_eq,h.near_frame k,p.region_eq]

lemma same_owner (k : dist z S.o ≤ s+2*t) (d : dist q z ≤ t) :
    p.owner alone X z q ↔ p.owner alone Y z q :=
  p.owner_agree alone_meas (h.2.2.within (by linarith [h.1.span_le]))

lemma local_site (k : dist z S.o ≤ s) :
    ∃ v ∈ (p.active X).pts, v ∈ (p.active Y).pts ∧ dist v z ≤ t := by
  obtain ⟨v,a,d⟩ := h.1.full z (by linarith [h.2.1,h.wide])
  exact ⟨v,a,(h.same_active (by linarith [dist_triangle v z S.o,h.wide])).mp a,
    by linarith [h.wide]⟩

lemma respects (k : dist z S.o ≤ s) :
    p.owner alone X z q ↔ p.owner alone Y z q := by
  obtain ⟨v,a,b,d⟩ := h.local_site k
  have f : dist z S.o ≤ s+2*t := by linarith [h.wide]
  exact ⟨fun o => (h.same_owner f ((p.wins_dist o a).trans d)).mp o,
    fun o => (h.same_owner f ((p.wins_dist o b).trans d)).mpr o⟩

lemma nearby (k : dist z S.o ≤ s) (o : p.owner alone X z q) : dist q S.o ≤ s+t := by
  obtain ⟨v,a,_,d⟩ := h.local_site k
  linarith [p.wins_dist o a,dist_triangle q z S.o]

variable (geo : Geodesic E)
include geo

lemma boundary (k : dist q S.o ≤ s+t)
    (o : p.owner alone X z q ∨ p.owner alone Y z q) :
    dist q z ≤ t := by
  by_contra! large
  obtain ⟨y,a,b⟩ := geo q z t h.wide.le large.le
  have d : dist y S.o ≤ s+2*t := by
    linarith [dist_triangle y q S.o,dist_comm q y]
  obtain ⟨v,hv,dv⟩ := h.1.full y (by linarith [h.2.1,h.wide])
  have av : v ∈ (p.active Y).pts :=
    (h.same_active (by linarith [dist_triangle v y S.o,h.wide])).mp hv
  have w : dist q z ≤ dist v z := o.elim (p.wins_dist · hv) (p.wins_dist · av)
  linarith [dist_triangle v y z,h.wide]

lemma bounded_cell (k : dist q S.o ≤ s+t) (a : z ∈ p.cell (X,q)) :
    dist z S.o ≤ s+2*t := by
  have := h.boundary geo k (Or.inl (show p.owner alone X z q from a))
  linarith [dist_triangle z q S.o,dist_comm q z]

lemma cells (k : dist q S.o ≤ s+t) : p.cell (X,q) = p.cell (Y,q) := by
  ext z
  change p.owner alone X z q ↔ p.owner alone Y z q
  by_cases d : dist q z ≤ t
  · exact h.same_owner (by linarith [dist_triangle z q S.o,dist_comm q z]) d
  exact iff_of_false (fun o => d (h.boundary geo k (Or.inl o)))
    (fun o => d (h.boundary geo k (Or.inr o)))

lemma views (k : dist q S.o ≤ s+t) : p.view (X,q) = p.view (Y,q) :=
  p.same_view (h.cells geo k) (h.near_frame k)

lemma same_seen (k : dist q S.o ≤ s+t) (u : Agree S.o (s+4*t) A B) :
    p.view (X,q) A = p.view (Y,q) B := by
  rw [← h.views geo k]
  apply (p.observer.sees _ _ _).mpr
  ext z
  exact and_congr_left fun hz => u z (by linarith [h.bounded_cell geo k hz,h.wide])

end Lens

end Layout
end Homogeneous
