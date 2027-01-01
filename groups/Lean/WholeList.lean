module

public import ScoreTest

@[expose] public section

/-!
# A bijection between local records and all input points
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

open UniversalPoisson.Codes (unitLaw)
open PoissonGroups.Binary (seeds unpack unpack_mp tape tape_meas decorate decorate_mp)
open PoissonGroups (avoid avoid_meas process_avoid)


open PoissonGroups.Binary (point present Pins)

abbrev ListAt (X : Config E) := (p.exterior X).pts ⊕ Pins (p.observations X)

def location (X : Config E) : p.ListAt X → E
  | .inl d => d.val
  | .inr a => p.chartAt a.1 X (PoissonGroups.Binary.point (p.observations X) a)

def serial (X : Config E) : p.ListAt X → ℕ × ℕ
  | .inl d => (0,position S.o (p.exterior X) d.val)
  | .inr a => (a.1+1,a.2.val)

lemma serial_injective (X : Config E) : Injective (p.serial X) := by
  rintro (u|⟨i,j⟩) (w|⟨l,k⟩) eq
  · exact congrArg Sum.inl (Subtype.ext (position_inj S.o (p.exterior X)
      u.property w.property (Prod.ext_iff.mp eq).2))
  · simp [serial] at eq
  · simp [serial] at eq
  have : i = l := Nat.succ.inj (Prod.ext_iff.mp eq).1
  subst l
  exact congrArg Sum.inr (congrArg (Sigma.mk i) (Fin.ext (Prod.ext_iff.mp eq).2))

lemma inside_pin (X : Config E) (a : Pins (p.observations X)) :
    p.location X (.inr a) ∈ X.pts ∧
    p.location X (.inr a) ∈ p.hole X (p.anchor a.1 X) := by
  have h := (p.read_box X (p.anchor a.1 X) _).mp (present _ a)
  exact ⟨h.1,(p.chart_hole _ _ _).mpr h.2⟩

lemma different (h : X ∈ p.plentiful) (d : (p.exterior X).pts) (a : Pins (p.observations X)) :
    p.location X (.inl d) ≠ p.location X (.inr a) := by
  intro e
  apply d.property.2 (p.anchor a.1 X) (p.is_selected h _)
  change p.location X (.inl d) ∈ p.hole X (p.anchor a.1 X)
  rw [e]
  exact (p.inside_pin _ _).2

lemma pin_unique (h : X ∈ p.plentiful)
    {a b : Pins (p.observations X)}
    (eq : p.location X (.inr a) = p.location X (.inr b)) : a = b := by
  have e : p.anchor a.1 X = p.anchor b.1 X := by
    by_contra n
    have ha := (p.inside_pin X a).2
    rw [eq] at ha
    exact Set.disjoint_left.mp (p.disjoint_balls X
      ((p.is_site _ _).mpr (p.is_selected h _))
      ((p.is_site _ _).mpr (p.is_selected h _)) n) ha (p.inside_pin X b).2
  have s := p.anchors_distinct h e
  rcases a with ⟨i,j⟩
  rcases b with ⟨l,k⟩
  change i = l at s
  subst l
  exact congrArg (Sigma.mk i) (enum_inj (⟨p.observations X i,rfl⟩ : Class E _)
    ((p.chartAt i X).injective eq))

lemma location_injective (h : X ∈ p.plentiful) : Injective (p.location X) := by
  rintro (u|a) (v|b) e
  · exact congrArg Sum.inl (Subtype.ext e)
  · exact (p.different h u b e).elim
  · exact (p.different h v a e.symm).elim
  exact congrArg Sum.inr (p.pin_unique h e)

lemma location_mem {z : E} : z ∈ Set.range (p.location X) ↔ z ∈ X.pts := by
  constructor
  · rintro ⟨a,rfl⟩
    cases a with
    | inl d => exact d.property.1
    | inr b => exact (p.inside_pin _ _).1
  intro hz
  by_cases h : z ∈ p.openArea X
  · exact ⟨.inl ⟨z,hz,h⟩,rfl⟩
  unfold openArea at h
  simp only [mem_ofPred_eq,not_forall,not_not] at h
  obtain ⟨y,hy,hole⟩ := h
  let i := p.rank X y
  have eq : p.anchor i X = y := p.anchor_rank ((p.is_site _ _).mpr hy)
  let w := (p.chartAt i X).symm z
  have a : w ∈ (p.observations X i).pts := by
    unfold w chartAt
    rw [← p.box_of_anchor,eq,p.read_at]
    exact ⟨hz,hole⟩
  let c : Class E (p.observations X i).card := ⟨p.observations X i,rfl⟩
  have b : w ∈ (sample (enum c)).pts := by rw [enum_sample]; exact a
  obtain ⟨j,hj⟩ := (mem_sample (enum_inj c)).mp b
  refine ⟨.inr ⟨i,j⟩,?_⟩
  change p.chartAt i X (enum c j) = z
  rw [hj]
  exact IsometryEquiv.apply_symm_apply _ _

end Layout
end Homogeneous
