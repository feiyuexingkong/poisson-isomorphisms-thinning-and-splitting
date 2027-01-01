module

public import LiftMarks

@[expose] public section

/-!
# Three colors on groups with large compact open subgroups

All three outputs use a single deterministic window. Marked outputs have
their product-intensity Poisson laws on the full position-mark space.
-/

open MeasureTheory Set Filter Function TopologicalSpace IIDCloud
open UniversalPoisson.Codes FinitePoissonSplitting
open scoped ENNReal Pointwise
noncomputable section
namespace PoissonGroups

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

def positions (Y : Config (G × ℝ)) := {x : G | ∃ u, (x,u) ∈ Y.pts}

def UniqueAt (Y : Config (G × ℝ)) : Prop :=
  ∀ x u v, (x,u) ∈ Y.pts → (x,v) ∈ Y.pts → u = v

variable [MeasurableSpace G] [BorelSpace G]

structure MarkWindow (H : Subgroup G) (F : Config G → Config (G × ℝ)) : Prop where
  meas : Measurable F
  single : ∀ X, UniqueAt (F X)
  finite : ∀ X, FinitePositions (F X)
  equiv : ∀ t (X : Config G), (F (X.translate t)).pts = shiftMarks t '' (F X).pts
  window : ∀ (K : Set G) (X Y : Config G), X.pts ∩ (K * (H : Set G)) =
    Y.pts ∩ (K * (H : Set G)) → (F X).pts ∩ (Prod.fst ⁻¹' K) =
      (F Y).pts ∩ (Prod.fst ⁻¹' K)

structure PlainWindow (H : Subgroup G) (A : Config G → Config G) : Prop where
  meas : Measurable A
  equiv : ∀ t (X : Config G), A (X.translate t) = (A X).translate t
  window : ∀ (K : Set G) (X Y : Config G), X.pts ∩ (K * (H : Set G)) =
    Y.pts ∩ (K * (H : Set G)) → (A X).pts ∩ K = (A Y).pts ∩ K

def LargeBlocks (η : Measure G) := ∀ r : ℝ, ∃ B : Block G, r ≤ η.real B.H

namespace Three
variable {a b c : ℝ} {η : Measure G} {D : Block G}

structure Window (η : Measure G) (a b c : ℝ) (H : Subgroup G) (A : Config G → Config G)
    (B C : Config G → Config (G × ℝ)) : Prop where
  plain : PlainWindow H A
  left : MarkWindow H B
  right : MarkWindow H C
  partition : ∀ X z, (z ∈ X.pts ↔ z ∈ (A X).pts ∨ z ∈ positions (B X) ∨ z ∈ positions (C X)) ∧
    (z ∈ (A X).pts → z ∉ positions (B X) ∧ z ∉ positions (C X)) ∧
    (z ∈ positions (B X) → z ∉ positions (C X))
  laws : ∀ μ, Config.Poisson η (a+(b+c)) μ → Config.Poisson η a (μ.map A) ∧
    Config.Poisson (η.prod unitLaw) b (μ.map B) ∧ Config.Poisson (η.prod unitLaw) c (μ.map C)

omit [BorelSpace G] [MeasurableSpace G] in
lemma lift_position {F : D.MarkRule} (X : Config G) (z : G) :
    z ∈ positions (D.runMarks F X) ↔ z ∈ X.pts ∧ (1 : D.H) ∈ (Marked.erase (F (D.read z X))).pts := by
  rw [Marked.mem_erase]
  constructor
  · rintro ⟨u,hx,hu⟩
    exact ⟨hx,(1,u),hu,rfl⟩
  rintro ⟨hx,⟨v,u⟩,hu,hv⟩
  change v = 1 at hv
  subst v
  exact ⟨u,hx,hu⟩

variable [T2Space G] [SecondCountableTopology G] [WeaklyLocallyCompactSpace G]

omit [WeaklyLocallyCompactSpace G] in
lemma lift_markWindow {F : D.MarkRule} (h : D.LocalMarks F)
    (single : ∀ X, UniqueMarks (F X)) : MarkWindow D.H (D.runMarks F) := by
  refine ⟨h.measurable,?_,D.finitePositions F,D.runMarks_translate F,D.runMarks_local F⟩
  intro X z u v hu hv
  exact congrArg Prod.snd (single (D.read z X) (1,u) hu.2 (1,v) hv.2 rfl)

variable [η.IsHaarMeasure]

theorem lift {F : Cloud D.H → Output D.H}
    (hnd : ¬ DiscreteTopology G) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (s : Split (D.normalized η) (lefts D.H) (a*η.real D.H) (b*η.real D.H) (c*η.real D.H) F) :
    Window η a b c D.H (D.run (fun X => (F X).1))
      (D.runMarks (fun X => (F X).2.1)) (D.runMarks (fun X => (F X).2.2)) := by
  have first : Thinning (lefts D.H) (fun X => (F X).1) :=
    ⟨s.meas.fst,fun X z hz => ((s.partition X).2.2 z).1.mpr (.inl hz),
      fun g hg X => congrArg Prod.fst (s.equiv g hg X)⟩
  have second : D.LocalMarks (fun X => (F X).2.1) :=
    ⟨s.meas.snd.fst,fun X z hz => ((s.partition X).2.2 z).1.mpr (.inr (.inl hz)),
      fun g hg X => congrArg (fun Y : Output D.H => Y.2.1) (s.equiv g hg X)⟩
  have third : D.LocalMarks (fun X => (F X).2.2) :=
    ⟨s.meas.snd.snd,fun X z hz => ((s.partition X).2.2 z).1.mpr (.inr (.inr hz)),
      fun g hg X => congrArg (fun Y : Output D.H => Y.2.2) (s.equiv g hg X)⟩
  refine ⟨⟨D.run_meas first,D.run_translate _,D.run_local _⟩,
    lift_markWindow second (fun X => (s.partition X).1),
    lift_markWindow third (fun X => (s.partition X).2.1),?_,?_⟩
  · intro X z
    have h := (s.partition (D.read z X)).2.2 1
    rw [D.mem_read] at h
    simp only [Block.atPoint,Subgroup.coe_one,mul_one] at h
    simp only [lift_position,Block.run,mem_ofPred_eq]
    tauto
  intro μ pm
  have pos := add_pos ha (add_pos hb hc)
  exact ⟨D.run_poisson η hnd pos ha first (by rw [add_mul,add_mul]; exact s.first) pm,
    second.poisson η hnd pos hb (by rw [add_mul,add_mul]; exact s.second) pm,
    third.poisson η hnd pos hc (by rw [add_mul,add_mul]; exact s.third) pm⟩

theorem group (η : Measure G) [η.IsHaarMeasure] (hnd : ¬ DiscreteTopology G)
    (large : LargeBlocks η) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∃ D : Block G, ∃ A B C, Window η a b c D.H A B C := by
  obtain ⟨r,h⟩ := eventually_atTop.1 (plan_eventually ha hb hc (le_refl 2))
  obtain ⟨D,hd⟩ := large r
  have := D.standard
  have := D.countableTopology
  have := D.probability η
  have := D.left_invariant η
  have := D.diffuse η hnd
  have plan := h (η.real D.H) hd
  rw [mul_comm _ a,mul_comm _ b,mul_comm _ c] at plan
  have v := D.volume_pos η
  have mp : ∀ g ∈ lefts D.H, MeasurePreserving g (D.normalized η) (D.normalized η) := by
    rintro _ ⟨g,rfl⟩
    exact measurePreserving_mul_left _ g
  obtain ⟨F,s⟩ := split_of_plan plan.some (mul_pos ha v) (mul_pos hb v) (mul_pos hc v) mp
    (fun _ hn => ⟨groupCode (D.normalized η) hn⟩)
  exact ⟨D,_,_,_,lift (D := D) hnd ha hb hc s⟩

end Three
end PoissonGroups
