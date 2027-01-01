module

public import CellProduct

@[expose] public section

/-!
# Explicit inverse identities on the auxiliary probability space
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


abbrev Tapes := ℕ → ℝ
abbrev Input (E : Type*) [MetricSpace E] := Config E × Config E × Tapes

def ValidSeed (u : Tapes) := ∀ i, p.key.encode () (p.sourcePoint (u i)) = u i

def realize (d : Input E) := (p.shuffle (d.1,d.2.2),d.2.1)

def recorded (d : Input E) := p.observer.collect ν (p.chartsAt d.1) d.2

def supplied (X Y : Config E) (u : Tapes) := p.recorded ν (X,Y,u)

def Reads (d : Input E) := ∀ i,
  (packed (Config E)).sample (p.lawAt ν d.1 (p.anchor i d.1)) (p.recorded ν d i) =
    (p.view (d.1,p.anchor i d.1) d.2.1,d.2.2 i)

omit [η.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts η] [NullSingletonClass η] in
lemma recorded_at (Y : Config E) (u : Tapes) (h : p.selected X q) :
    p.supplied ν X Y u (p.rank X q) =
      put ν p.view_meas (X,q) (Y,u (p.rank X q)) := by
  change put ν p.view_meas (X,p.anchor (p.rank X q) X) (Y,u (p.rank X q)) = _
  rw [p.anchor_rank ((p.is_site _ _).mpr h)]

lemma packed_input (X Y : Config E) (u : Tapes) (hu : p.ValidSeed u) :
    p.pack ν (p.realize (X,Y,u)) = p.shuffle (X,p.supplied ν X Y u) := by
  let w := u ∘ p.rank X
  refine p.repeat_change X w (p.combine ν (p.changeAll X w) Y)
    (p.supplied ν X Y u ∘ p.rank X) ?_
  intro q h
  rw [comp_apply,p.recorded_at ν Y u (p.active_selected h),combine,
    p.change_key h,show p.key.encode () (p.sourcePoint (w q)) = u (p.rank X q) from hu _]
  have v := p.change_view (p.active_selected h) w
  rw [put,put,show shape ν p.view_meas (p.changeAll X w,q) =
    shape ν p.view_meas (X,q) from p.law_congr ν v,v]

lemma unpacked_at (Y : Config E) (u : Tapes) (h : q ∈ (p.active X).pts)
    (hv : p.ValidSeed (p.supplied ν X Y u)) (a : p.Reads ν (X,Y,u)) :
    p.unpack ν (p.shuffle (X,p.supplied ν X Y u)) q =
      (p.view (X,q) Y,u (p.rank X q)) := by
  let v := p.supplied ν X Y u ∘ p.rank X
  change p.unpack ν (p.changeAll X v) q = _
  rw [p.change_unpack ν h v (hv _)]
  have e := a (p.rank X q)
  change (packed (Config E)).sample (p.lawAt ν X (p.anchor (p.rank X q) X))
    (v q) = (p.view (X,p.anchor (p.rank X q) X) Y,u (p.rank X q)) at e
  rwa [p.anchor_rank ((p.is_site _ _).mpr (p.active_selected h))] at e


lemma recover_input (h : p.Regular alone X) (Y : Config E) (u : Tapes)
    (hu : p.ValidSeed u) (hv : p.ValidSeed (p.supplied ν X Y u))
    (a : p.Reads ν (X,Y,u)) :
    p.split ν (p.pack ν (p.realize (X,Y,u))) = p.realize (X,Y,u) := by
  rw [p.packed_input ν X Y u hu]
  let v := p.supplied ν X Y u ∘ p.rank X
  have t (q) (hq : q ∈ (p.active X).pts) :
      p.unpack ν (p.changeAll X v) q = (p.view (X,q) Y,u (p.rank X q)) :=
    p.unpacked_at ν Y u hq hv a
  apply Prod.ext
  · exact p.repeat_change X v (fun q => (p.unpack ν (p.changeAll X v) q).2)
      (u ∘ p.rank X) (fun q hq => congrArg Prod.snd (t q hq))
  change p.insertCells (p.changeAll X v) (fun q => (p.unpack ν (p.changeAll X v) q).1) = Y
  apply Config.ext
  ext z
  let q := p.host alone X z
  have hq : p.owner alone X z q := p.host_wins h _
  have own := (p.change_owner X v z q).mpr hq
  rw [p.insert_read own,p.change_chart (p.owner_site hq),t q hq.1,p.view_read,
    and_iff_left hq]


end Layout
end Homogeneous
