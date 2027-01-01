module

public import ProperMetric
public import EraseMarks

@[expose] public section

/-!
# A finitary splitting on every nondiscrete noncompact lcsc group
-/

open Set Function Filter TopologicalSpace MeasureTheory Metric Bornology
open Homogeneous
open scoped NNReal

noncomputable section
namespace PoissonGroups

section
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G]


/-- Agreement on a finite or compact observation region can be checked
from a suitable compact input region, almost surely. No auxiliary
metric is part of the statement. -/
def Finitary (μ : Measure (Config G)) (A B : Config G → Config G) :=
  ∀ᵐ X ∂μ, ∀ K : Set G, IsCompact K → ∃ D : Set G, IsCompact D ∧
    ∀ Y, X.pts ∩ D = Y.pts ∩ D →
      (A X).pts ∩ K = (A Y).pts ∩ K ∧ (B X).pts ∩ K = (B Y).pts ∩ K

structure FinitarySplit (η : Measure G) (a b : ℝ)
    (A B : Config G → Config G) : Prop where
  measA : Measurable A
  measB : Measurable B
  leftA : ∀ g : G, ∀ X, A (Config.translate g X) = (A X).translate g
  leftB : ∀ g : G, ∀ X, B (Config.translate g X) = (B X).translate g
  part : ∀ X, ∀ z, (z ∈ X.pts ↔ z ∈ (A X).pts ∨ z ∈ (B X).pts) ∧
    (z ∈ (A X).pts → z ∉ (B X).pts)
  laws : ∀ μ : Measure (Config G), Config.Poisson η (a+b) μ →
    Config.Poisson η a (μ.map A) ∧ Config.Poisson η b (μ.map B) ∧ Finitary μ A B

end

section
variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [ProperSpace G] [IsIsometricSMul G G]
  {η : Measure G} [η.IsHaarMeasure] {Y Z : MarkedMap G} {a b : ℝ≥0}
  {μ : Measure (Config G)}

def strip (Y : MarkedMap G) : Config G → Config G := toSimple ∘ erase Y ∘ toMetric

omit [MeasurableSpace G] [BorelSpace G] in
lemma metric_translate (g : G) (X : Config G) :
    toMetric (X.translate g) =
      UniversalPoisson.Config.carry (IsometryEquiv.mulLeft g) (toMetric X) := by
  apply UniversalPoisson.Config.ext
  ext x
  change g⁻¹*x ∈ X.pts ↔ ∃ y ∈ X.pts, g*y = x
  exact ⟨fun h => ⟨_,h,mul_inv_cancel_left _ _⟩,by
    rintro ⟨y,hy,rfl⟩
    rwa [inv_mul_cancel_left]⟩

lemma strip_meas (h : Painted (Triples.translations η) Y) :
    Measurable (strip Y) := toSimple_meas.comp (h.erase_meas.comp toMetric_meas)

lemma strip_left (h : Painted (Triples.translations η) Y) (g : G) (X : Config G) :
    strip Y (X.translate g) = (strip Y X).translate g := by
  apply simpleEquiv.symm.injective
  change erase Y (toMetric (X.translate g)) = toMetric ((strip Y X).translate g)
  rw [metric_translate,metric_translate,h.erased_equiv (g := IsometryEquiv.mulLeft g)
    (show IsometryEquiv.mulLeft g ∈ (Triples.translations η).moves from ⟨g,rfl⟩)]
  rfl

lemma strip_law [NullSingletonClass η] (h : Painted (Triples.translations η) Y)
    (P : UniversalPoisson.Poisson (η.prod UniversalPoisson.Codes.unitLaw) a
      ((μ.map toMetric).map Y)) :
    Config.Poisson η (a:ℝ) (μ.map (strip Y)) := by
  have e := simple_of_metric (h.erase_law P)
  rwa [Measure.map_map h.erase_meas toMetric_meas,Measure.map_map toSimple_meas
    (h.erase_meas.comp toMetric_meas)] at e

lemma strip_agree (h : Painted (Triples.translations η) Y)
    {s : ℝ} {K : Set G} (k : K ⊆ closedBall (1:G) s) {X X' : Config G}
    (e : agrees Y 1 s (toMetric X) (toMetric X')) :
    (strip Y X).pts ∩ K = (strip Y X').pts ∩ K := by
  ext z
  by_cases hz : z ∈ K
  · rw [mem_inter_iff,mem_inter_iff,and_iff_left hz,and_iff_left hz]
    exact h.erased_agree e z (mem_closedBall.mp (k hz))
  simp [hz]

theorem finitary_of_pair [NullSingletonClass η]
    (h : MarkedPair (Triples.translations η) a b Y Z) :
    FinitarySplit η a b (strip Y) (strip Z) := by
  refine ⟨strip_meas h.first,strip_meas h.second,strip_left h.first,strip_left h.second,?_,?_⟩
  · intro X z
    change (z ∈ X.pts ↔ z ∈ (erase Y (toMetric X)).pts ∨ z ∈ (erase Z (toMetric X)).pts) ∧
      (z ∈ (erase Y (toMetric X)).pts → z ∉ (erase Z (toMetric X)).pts)
    rw [h.first.mem,h.second.mem]
    exact h.parts (toMetric X) z
  intro μ P
  have P' : UniversalPoisson.Poisson η (a+b) (μ.map toMetric) := metric_of_simple P
  obtain ⟨hy,hz,hf,_⟩ := h.law P'
  refine ⟨strip_law h.first hy,strip_law h.second hz,?_⟩
  filter_upwards [ae_of_ae_map toMetric_meas.aemeasurable hf] with X hx K hk
  obtain ⟨s,k⟩ := (isBounded_iff_subset_closedBall (1:G)).mp hk.isBounded
  obtain ⟨D,hd⟩ := hx 1 s
  refine ⟨closedBall 1 D,isCompact_closedBall _ _,fun X' e => ?_⟩
  have same : Agree 1 D (toMetric X) (toMetric X') := by
    intro z hz
    have := Set.ext_iff.mp e z
    rwa [mem_inter_iff,mem_inter_iff,and_iff_left (mem_closedBall.mpr hz),
      and_iff_left (mem_closedBall.mpr hz)] at this
  exact ⟨strip_agree h.first k (hd _ same).1,strip_agree h.second k (hd _ same).2⟩

end

/-- Wilkens' Question 2. The proof uses the finite-frame construction
and a dyadic word metric also for the compactly generated case. -/
theorem wilkens_all {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    [WeaklyLocallyCompactSpace G] [NoncompactSpace G] (η : Measure G) [η.IsHaarMeasure]
    (hnd : ¬ DiscreteTopology G) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ A B, FinitarySplit η a b A B := by
  obtain ⟨P⟩ := Struble.basis_exists G
  let : MetricSpace G := P.metric
  have : IsIsometricSMul G G := P.invariant
  have : ProperSpace G := P.proper
  have := haar_diffuse η hnd
  obtain ⟨Y,Z,h⟩ := Triples.marked η hnd (a := ⟨a,ha.le⟩) (b := ⟨b,hb.le⟩)
    (NNReal.coe_pos.mp ha) (NNReal.coe_pos.mp hb)
  exact ⟨_,_,finitary_of_pair h⟩

end PoissonGroups
