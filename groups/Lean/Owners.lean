module

public import Nearest

@[expose] public section

/-!
# Locality and covariance of comparison with competing sites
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


def owner (V : Set (Cloud E)) (X : Config E) (z q : E) :=
  p.wins X (p.live V X) z q

lemma owner_site (h : p.owner V X z q) : p.selected X q := (p.live_iff.mp h.1).1

lemma owner_move {g : E ≃ᵢ E} (a : g ∈ S.moves) (m : MeasurableSet V) :
    p.owner V (carry g X) (g z) (g q) ↔ p.owner V X z q := by
  unfold owner wins
  rw [(p.live_stationary m).move _ a,carry_mem]
  apply and_congr_right
  intro h
  have e (y : E) (hy : y ∈ (p.live V X).pts) :
      p.ahead (carry g X) (g z) (g q) (g y) ↔ p.ahead X z q y := by
    simp only [ahead,g.isometry.dist_eq,p.label_move a (p.live_iff.mp h).1.1.1,
      p.label_move a (p.live_iff.mp hy).1.1.1]
  constructor
  · exact fun f y hy n => (e _ hy).mp (f _ ((carry_mem _ _ _).mpr hy) (g.injective.ne n))
  intro f y
  obtain ⟨u,rfl⟩ := g.surjective y
  rw [carry_mem]
  exact fun hu n => (e _ hu).mpr (f _ hu (fun he => n (congrArg g he)))

lemma owner_forward (m : MeasurableSet V) (a : p.owner V X z q)
    (e : Agree z (p.span + dist q z) X Y) : p.owner V Y z q := by
  have hq : Agree q p.span X Y := e.within le_rfl
  have s := p.live_stationary m
  refine ⟨(s.local_test hq).mp a.1,?_⟩
  intro y hy n
  rcases lt_or_ge (dist q z) (dist y z) with h|h
  · exact Or.inl h
  have ey : Agree y p.span X Y := e.within (by linarith)
  have uy := (s.local_test ey).mpr hy
  have l := p.label_agree (p.owner_site a).1.1 (p.small_range hq)
  have k := p.label_agree (p.live_iff.mp uy).1.1.1 (p.small_range ey)
  unfold ahead
  rw [← l,← k]
  exact a.2 y uy n

lemma owner_agree (m : MeasurableSet V)
    (e : Agree z (p.span + dist q z) X Y) :
    p.owner V X z q ↔ p.owner V Y z q :=
  ⟨fun a => p.owner_forward m a e,fun a => p.owner_forward m a e.symm⟩

lemma owner_meas (m : MeasurableSet V) {T : Type*} [MeasurableSpace T]
    {f : T → Config E} {u v : T → E} (mf : Measurable f)
    (mu : Measurable u) (mv : Measurable v) :
    MeasurableSet {t | p.owner V (f t) (u t) (v t)} :=
  p.wins_meas mf ((p.live_stationary m).meas.comp mf) mu mv

def Regular (V : Set (Cloud E)) (X : Config E) :=
  X ∈ p.plentiful ∧ (p.live V X).pts.Infinite ∧ InjOn (p.label X) (p.sites X).pts

def host (V : Set (Cloud E)) (X : Config E) (z : E) :=
  p.nearest X (p.live V X) z

lemma host_meas (m : MeasurableSet V) {T : Type*} [MeasurableSpace T]
    {f : T → Config E} {u : T → E} (mf : Measurable f) (mu : Measurable u) :
    Measurable (fun t => p.host V (f t) (u t)) :=
  p.nearest_meas mf ((p.live_stationary m).meas.comp mf) mu

lemma host_wins (h : p.Regular V X) (z : E) : p.owner V X z (p.host V X z) :=
  p.nearest_wins h.2.1.nonempty (h.2.2.mono inter_subset_left) _

lemma host_of (h : p.owner V X z q) : p.host V X z = q := p.nearest_of h

end Layout
end Homogeneous
