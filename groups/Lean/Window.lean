module

public import CompactSplit
public import GroupPoisson

@[expose] public section

/-!
# A bounded-window splitting and the remaining case of Question 2

The rule acts on all locally finite simple configurations. It commutes
pointwise with left translations, preserves every point in exactly one
output and gives both specified Poisson laws. To decide the two outputs
in a set K it suffices to know the input on K H.
-/

open MeasureTheory Set Filter Function TopologicalSpace IIDCloud
open FinitePoissonSplitting
open scoped ENNReal Pointwise

noncomputable section
namespace PoissonGroups

section
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G]

structure WindowSplit (η : Measure G) (a b : ℝ) (H : Subgroup G)
    (A B : Config G → Config G) : Prop where
  measA : Measurable A
  measB : Measurable B
  leftA : ∀ g : G, ∀ X, A (Config.translate g X) = (A X).translate g
  leftB : ∀ g : G, ∀ X, B (Config.translate g X) = (B X).translate g
  part : ∀ X, ∀ z, (z ∈ X.pts ↔ z ∈ (A X).pts ∨ z ∈ (B X).pts) ∧
    (z ∈ (A X).pts → z ∉ (B X).pts)
  laws : ∀ μ : Measure (Config G), Config.Poisson η (a+b) μ →
    Config.Poisson η a (μ.map A) ∧ Config.Poisson η b (μ.map B)
  window : ∀ (K : Set G) (X Y : Config G),
    X.pts ∩ (K * (H : Set G)) = Y.pts ∩ (K * (H : Set G)) →
    (A X).pts ∩ K = (A Y).pts ∩ K ∧ (B X).pts ∩ K = (B Y).pts ∩ K

variable {η : Measure G} {a b : ℝ} {H : Subgroup G} {A B : Config G → Config G}

lemma WindowSplit.swap (s : WindowSplit η a b H A B) : WindowSplit η b a H B A := by
  refine ⟨s.measB,s.measA,s.leftB,s.leftA,?_,?_,fun K X Y h => (s.window K X Y h).symm⟩
  · intro X z
    have := s.part X z
    tauto
  · intro μ hm
    rw [add_comm] at hm
    exact (s.laws _ hm).symm

lemma WindowSplit.window_of_subset (s : WindowSplit η a b H A B)
    (K L : Set G) (X Y : Config G) (h : X.pts ∩ L = Y.pts ∩ L)
    (sub : K * (H : Set G) ⊆ L) :
    (A X).pts ∩ K = (A Y).pts ∩ K ∧ (B X).pts ∩ K = (B Y).pts ∩ K := by
  apply s.window
  have e := congrArg (fun D => D ∩ (K * (H : Set G))) h
  simpa only [Set.inter_assoc,Set.inter_eq_self_of_subset_right sub] using e

lemma WindowSplit.coset (s : WindowSplit η a b H A B)
    (g : G) (X Y : Config G)
    (h : X.pts ∩ (g • (H : Set G)) = Y.pts ∩ (g • (H : Set G))) :
    (A X).pts ∩ (g • (H : Set G)) = (A Y).pts ∩ (g • (H : Set G)) ∧
    (B X).pts ∩ (g • (H : Set G)) = (B Y).pts ∩ (g • (H : Set G)) := by
  apply s.window_of_subset _ _ _ _ h
  rintro z ⟨_,⟨x,hx,rfl⟩,y,hy,rfl⟩
  exact ⟨x*y,H.mul_mem hx hy,(mul_assoc g x y).symm⟩

variable [BorelSpace G] [T2Space G] [SecondCountableTopology G]
  [WeaklyLocallyCompactSpace G]

/-- Any equivariant finite-block split lifts to the group with the same
block as its deterministic window. -/
theorem Block.lift_split (D : Block G) (η : Measure G) [η.IsHaarMeasure]
    (hnd : ¬ DiscreteTopology G) (ha : 0 < a) (hb : 0 < b)
    {F P : Cloud D.H → Cloud D.H} {m : ℕ}
    (s : BlockSplit (D.normalized η) (lefts D.H) (a * η.real D.H) (b * η.real D.H) m F P) :
    WindowSplit η a b D.H (D.run F) (D.run P) := by
  refine ⟨D.run_meas s.left,D.run_meas s.right,D.run_translate _,D.run_translate _,
    D.run_pair s.part,?_,fun K X Y h => ⟨D.run_local _ K X Y h,D.run_local _ K X Y h⟩⟩
  intro μ hm
  exact ⟨D.run_poisson η hnd (add_pos ha hb) ha s.left (by rw [add_mul]; exact s.lawA) hm,
    D.run_poisson η hnd (add_pos ha hb) hb s.right (by rw [add_mul]; exact s.lawB) hm⟩

/-- Theorem on bounded-window splitting, with the explicit volume condition. -/
theorem bounded_window_split (η : Measure G) [η.IsHaarMeasure]
    (hnd : ¬ DiscreteTopology G) (H : Subgroup G)
    (ho : IsOpen (H : Set G)) (hc : IsCompact (H : Set G))
    (hb : 0 < b) (hle : b ≤ a) (hv : 9*a / b^2 ≤ η.real H) :
    ∃ A B, WindowSplit η a b H A B := by
  let D : Block G := ⟨H,ho,hc⟩
  have := D.standard
  have := D.countableTopology
  have := D.probability η
  have := D.left_invariant η
  have := D.diffuse η hnd
  obtain ⟨scale,le⟩ := scale_from_volume hb hle hv
  obtain ⟨F,P,s⟩ := translation_block (ν := D.normalized η) scale le
  exact ⟨_,_,D.lift_split η hnd (hb.trans_le hle) hb s⟩

/-- The remaining case in Wilkens' Question 2 at arbitrary positive rates.
Both outputs use the same deterministic compact open window. -/
theorem wilkens_remaining [NoncompactSpace G] (η : Measure G) [η.IsHaarMeasure]
    (hnd : ¬ DiscreteTopology G) (h : Remaining G) (ha : 0 < a) (hb : 0 < b) :
    ∃ H : Subgroup G, IsOpen (H : Set G) ∧ IsCompact (H : Set G) ∧
      ∃ A B, WindowSplit η a b H A B := by
  rcases le_total b a with hle|hle
  · obtain ⟨H,ho,hc,hv⟩ := large_block η h (9*a / b^2)
    exact ⟨H,ho,hc,bounded_window_split η hnd H ho hc hb hle hv⟩
  · obtain ⟨H,ho,hc,hv⟩ := large_block η h (9*b / a^2)
    obtain ⟨F,P,s⟩ := bounded_window_split η hnd H ho hc ha hle hv
    exact ⟨H,ho,hc,P,F,s.swap⟩
end

section Metric
variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] {η : Measure G} {a b : ℝ} {H : Subgroup G}
  {A B : Config G → Config G}

/-- In every compatible left-invariant metric one deterministic radius works
for all closed unit balls, all configurations, and both outputs. -/
theorem WindowSplit.radius (s : WindowSplit η a b H A B)
    (hc : IsCompact (H : Set G)) (hl : ∀ g x y : G, dist (g*x) (g*y) = dist x y) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ (g : G) (X Y : Config G),
      X.pts ∩ Metric.closedBall g R = Y.pts ∩ Metric.closedBall g R →
      (A X).pts ∩ Metric.closedBall g 1 = (A Y).pts ∩ Metric.closedBall g 1 ∧
      (B X).pts ∩ Metric.closedBall g 1 = (B Y).pts ∩ Metric.closedBall g 1 := by
  have cont : Continuous (fun z : G => dist z 1) := continuous_id.dist continuous_const
  obtain ⟨r,hr⟩ := hc.bddAbove_image cont.continuousOn
  have hp : 0 ≤ r := (dist_nonneg (x := (1:G)) (y := 1)).trans (hr ⟨1,H.one_mem,rfl⟩)
  refine ⟨r+1,by linarith,?_⟩
  intro g X Y h
  apply s.window_of_subset _ _ _ _ h
  rintro z ⟨x,hx,y,hy,rfl⟩
  have d : dist (x*y) x = dist y 1 := by simpa using hl x y 1
  exact Metric.mem_closedBall.mpr ((dist_triangle (x*y) x g).trans
    (add_le_add (d.le.trans (hr ⟨y,hy,rfl⟩)) (Metric.mem_closedBall.mp hx)))

end Metric
end PoissonGroups
