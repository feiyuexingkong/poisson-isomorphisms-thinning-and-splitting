module

public import SeedFrames

@[expose] public section

/-! # Joint measurability of the frame, address and seed maps -/

open MeasureTheory Set Filter Function IIDCloud EquivariantThinning.Cube
open UniversalPoisson.Codes FinitePoissonSplitting
open scoped ENNReal

noncomputable section
namespace PoissonGroups
namespace Binary

variable {I J S T Y : Type*} {m : ℕ} [MeasurableSpace S]
    [MeasurableSpace T] [MeasurableSpace Y]

lemma varying [MeasurableSpace J] [MeasurableSingletonClass J] [Countable J]
    {a : T → J} (ma : Measurable a) (f : J → T → Y) (mf : ∀ j, Measurable (f j)) :
    Measurable (fun x => f (a x) x) := by
  have h : Measurable (uncurry f) :=
    measurable_from_prod_countable_right fun j => mf j
  exact h.comp (ma.prodMk measurable_id)

lemma ready_meas (i : I) : MeasurableSet {v : Views I S m | ready v i} :=
  measurableSet_lt measurable_const (measurable_pi_apply i).snd.fst

lemma donor_meas (i : I) : MeasurableSet {v : Views I S m | donor v i} :=
  measurable_active.preimage (measurable_pi_apply i)

namespace Nest

variable (N : Nest I) (K : Frames I S m) [Countable I]

lemma level_meas (i : I) {p : T → I → Prop} (mp : ∀ j, MeasurableSet {z | p z j}) :
    Measurable (fun z => N.level (p z) i) := by
  apply seek_meas
  intro k
  simp only [ofPred_exists,ofPred_and]
  exact MeasurableSet.iUnion fun j => (MeasurableSet.const _).inter (mp j)

variable [MeasurableSpace I] [MeasurableSingletonClass I]

omit [MeasurableSingletonClass I] in
lemma frame_meas (i : I) (k : ℕ) : Measurable (fun v => N.frame K v i k) :=
  winner_meas i _ ready_meas (fun j => K.label_meas.comp (measurable_pi_apply j).snd.snd)

omit [MeasurableSingletonClass I] in
lemma reference_meas (i : I) : Measurable (fun v => N.reference K v i) :=
  varying (N.level_meas i ready_meas) (fun k v => N.frame K v i k) (N.frame_meas K i)

lemma coordinates_meas {v : T → Views I S m} {j : T → I} (mv : Measurable v)
    (mj : Measurable j) (i : I) :
    Measurable (fun p : T × S => coordinates K (v p.1) (j p.1) i p.2) := by
  refine varying (mj.comp measurable_fst) (fun k p => coordinates K (v p.1) k i p.2) ?_
  intro k
  exact (K.key_meas k i).comp
    ((((measurable_pi_apply k).comp (mv.comp measurable_fst)).snd.snd).prodMk measurable_snd)

variable [StandardBorelSpace S]

theorem route_meas : RouteMeas (N.route K) := by
  intro i
  let v := fun p : Tags I S m × S => p.1.1
  have mv : Measurable v := measurable_fst.fst
  have ml := (N.level_meas i donor_meas).comp mv
  let w := fun (k : ℕ) (p : Tags I S m × S) =>
    winner i (N.cell i k) (donor (v p)) p.1.2
  have mw (k : ℕ) : Measurable (w k) :=
    winner_meas i _ (fun j => (donor_meas j).preimage mv)
      (fun j => (measurable_pi_apply j).comp measurable_fst.snd)
  let a := fun k (p : Tags I S m × S) => N.frame K (v p) i k
  let u := fun k p => coordinates K (v p) (a k p)
  have mu (k j) : Measurable (fun z : (Tags I S m × S) × S => u k z.1 j z.2) :=
    coordinates_meas K mv ((N.frame_meas K i k).comp mv) j
  let r := fun k (p : Tags I S m × S) =>
    rank (N.cell i k) (targets (v p)) (u k p) (u k p i p.2)
  have mr (k) : Measurable (r k) :=
    rank_meas _ (targets_meas.comp mv) (mu k) ((mu k i).comp
      (measurable_id.prodMk measurable_snd))
  exact (varying ml w mw).prodMk (ml.prodMk (varying ml r mr))

omit [StandardBorelSpace S] in
lemma source_param (m : ℕ) (a : T → ℕ) (b : ℕ → T × Cloud S → ℝ)
    (ma : Measurable a) (mb : ∀ n, Measurable (b n)) :
    Measurable (fun p : T × Token S =>
      if m < a p.1 then p.2.1 else b (a p.1) (p.1,p.2.2)) := by
  have a' : Measurable (fun p : T × Token S => a p.1) := ma.comp measurable_fst
  have mp : Measurable (fun p : T × Token S => (p.1,p.2.2)) :=
    measurable_fst.prodMk measurable_snd.snd
  have mc : Measurable (fun p : T × Token S => p.2.1) := measurable_snd.fst
  have mh : MeasurableSet {p : T × Token S | m < a p.1} := measurableSet_lt measurable_const a'
  exact Measurable.ite mh mc (varying a' (fun n p => b n (p.1,p.2.2))
    (fun n => (mb n).comp mp))

theorem source_meas (ν : Measure S) [IsProbabilityMeasure ν] :
    SourceMeas (N.source K ν) := by
  intro i
  let u := fun v => coordinates K v (N.reference K v i) i
  have mu : Measurable (uncurry u) := coordinates_meas K (v := id)
    (j := fun z => N.reference K z i) measurable_id (N.reference_meas K i) i
  exact source_param m (fun v : Views I S m => (v i).2.1)
    (fun n p => percentile ν n (u p.1) p.2) (measurable_pi_apply i).snd.fst
    (fun n => percentile_meas ν n (f := u) mu)

end Nest

end Binary
end PoissonGroups
