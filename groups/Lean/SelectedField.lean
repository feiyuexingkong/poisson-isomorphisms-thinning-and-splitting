module

public import SitesBorel

@[expose] public section

/-!
# The selected field in fixed coordinates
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

variable [BorelSpace E] [ProperSpace E]

def plentiful := {X | (p.sites X).pts.Infinite}

def anchor (i : ℕ) (X : Config E) : E := by
  have : Nonempty E := ⟨S.o⟩
  exact numbered S.o (p.sites X) i

def chartAt (i : ℕ) (X : Config E) := chart (F := F) X (p.anchor i X)

def observations := contents p.w r p.chartAt

lemma plentiful_meas : MeasurableSet p.plentiful := by
  have : Nonempty E := ⟨S.o⟩
  exact p.sites_meas infinite_meas

lemma anchor_meas (i : ℕ) : Measurable (p.anchor i) := by
  have : Nonempty E := ⟨S.o⟩
  exact (numbered_meas S.o).comp (p.sites_meas.prodMk measurable_const)

lemma is_selected (h : X ∈ p.plentiful) (i : ℕ) : p.selected X (p.anchor i X) := by
  have : Nonempty E := ⟨S.o⟩
  exact (p.is_site _ _).mp (numbered_good S.o (x := p.sites X) h i).1

lemma anchors_distinct (h : X ∈ p.plentiful) : Injective (fun i => p.anchor i X) := by
  have : Nonempty E := ⟨S.o⟩
  exact numbered_injective S.o (x := p.sites X) h

lemma chartAt_stable (h : X ∈ p.plentiful) (e : p.Edits X Y) (i : ℕ) :
    p.chartAt i Y = p.chartAt i X := by
  have a : p.anchor i Y = p.anchor i X := by unfold anchor; rw [p.sites_stable e]
  unfold chartAt
  rw [a]
  exact (p.chart_agree (p.unchanged e (Or.inl (p.is_selected h i).1.1))).symm

omit [BorelSpace E] [ProperSpace E] in
lemma ball_positive [η.IsOpenPosMeasure] : η (closedBall p.w r) ≠ 0 :=
  (measure_closedBall_pos η p.w p.hr).ne'

lemma protected_field [η.IsOpenPosMeasure] :
    ProtectedFamily η p.w r p.chartAt p.plentiful p.exterior := by
  refine ⟨p.ball_positive,p.plentiful_meas,p.exterior_meas,
    fun i => p.center_meas measurable_id (p.anchor_meas i),
    fun i => reverse_meas F measurable_fst ((p.anchor_meas i).comp measurable_fst)
      measurable_snd,?_,?_,?_,?_⟩
  · intro i X h
    exact S.preserve _ (S.inv _ (F.acts _ (p.is_selected h i).1.1.1))
  · intro i X h z hz hd
    exact (p.is_selected h i).2 z hz
      (mem_closedBall.mpr (hd.trans (by linarith [p.positiveR])))
  · intro X h i j ne
    change Disjoint (region _ _) (region _ _)
    unfold chartAt
    rw [p.region_eq,p.region_eq]
    exact (p.guards_disjoint (p.is_selected h i).1 (p.is_selected h j).1
      (fun e => ne (p.anchors_distinct h e.symm))).mono (p.hole_sub _ _) (p.hole_sub _ _)
  intro i X h Y he
  unfold chartAt at he
  rw [p.region_eq] at he
  have e := p.edits_one (p.is_selected h i) he
  exact ⟨by unfold plentiful; rw [mem_ofPred_eq,p.sites_stable e]; exact h,
    p.exterior_stable e,p.chartAt_stable h e⟩

theorem observation_law [η.IsOpenPosMeasure] [NullSingletonClass η]
    {μ : Measure (Config E)} {a : ℝ≥0} (P : Poisson η a μ)
    (full : ∀ᵐ X ∂μ, X ∈ p.plentiful) :
    MeasurePreserving (fun X => (p.exterior X,p.observations X)) μ
      ((μ.map p.exterior).prod (Measure.infinitePi (fun _ : ℕ =>
        process (onSet η (closedBall p.w r)) (a * η.real (closedBall p.w r))))) :=
  p.protected_field.independent P full

end Layout
end Homogeneous
