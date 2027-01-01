module

public import CellUnion
public import IsoTools

@[expose] public section

/-!
# One fixed pair of maps for adding a given independent Poisson process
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

open UniversalPoisson.Codes
open ProbabilityTheory
variable [η.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts η] [NullSingletonClass η]

variable [Nonempty E] (ν : Measure (Config E)) [IsProbabilityMeasure ν]


scoped instance nonemptyConfig (E : Type*) [MetricSpace E] :
    Nonempty (Config E) := ⟨ofCloud ∅⟩

def lawAt (X : Config E) (q : E) := shape ν p.view_meas (X,q)

def combine (X Y : Config E) (q : E) :=
  put ν p.view_meas (X,q) (Y,p.seed X q)

def unpack (X : Config E) (q : E) :=
  (packed (Config E)).sample (p.lawAt ν X q) (p.seed X q)

def pack (d : Config E × Config E) := p.changeAll d.1 (p.combine ν d.1 d.2)

def old (X : Config E) := p.changeAll X (fun q => (p.unpack ν X q).2)

def extraProcess (X : Config E) := p.insertCells X (fun q => (p.unpack ν X q).1)

def split (X : Config E) := (p.old ν X,p.extraProcess ν X)

lemma pack_meas : Measurable (p.pack ν) := by
  refine p.change_meas (T := Config E × Config E) (f := Prod.fst)
    (u := fun d => p.combine ν d.1 d.2) measurable_fst ?_
  have m : Measurable (fun t : (Config E × Config E) × E =>
      ((t.1.1,t.2),t.1.2,p.seed t.1.1 t.2)) :=
    (measurable_fst.fst.prodMk measurable_snd).prodMk
      (measurable_fst.snd.prodMk (p.seed_meas measurable_fst.fst measurable_snd))
  change Measurable (uncurry (put ν p.view_meas) ∘
    (fun t : (Config E × Config E) × E => ((t.1.1,t.2),t.1.2,p.seed t.1.1 t.2)))
  exact (put_meas ν p.view p.view_meas).comp m

lemma unpack_meas : Measurable (uncurry (p.unpack ν)) :=
  (packed (Config E)).ms.comp ((shape_meas ν _ p.view_meas).prodMk
    (p.seed_meas measurable_fst measurable_snd))

lemma split_meas : Measurable (p.split ν) :=
  (p.change_meas (f := id) (u := fun X q => (p.unpack ν X q).2) measurable_id
    (p.unpack_meas ν).snd).prodMk
    (p.insert_meas (f := id) (W := fun X q => (p.unpack ν X q).1) measurable_id
      (p.unpack_meas ν).fst)

omit [Nonempty E] [η.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts η]
  [NullSingletonClass η] in
lemma law_congr (e : p.view (X,q) = p.view (Y,y)) :
    p.lawAt ν X q = p.lawAt ν Y y :=
  Subtype.ext (congrArg (Measure.map · ν) e)

lemma change_unpack (h : q ∈ (p.active X).pts) (u : E → ℝ)
    (good : p.key.encode () (p.sourcePoint (u q)) = u q) :
    p.unpack ν (p.changeAll X u) q =
      (packed (Config E)).sample (p.lawAt ν X q) (u q) := by
  rw [unpack,p.change_key h,good,
    p.law_congr ν (p.change_view (p.active_selected h) u)]


end Layout
end Homogeneous
