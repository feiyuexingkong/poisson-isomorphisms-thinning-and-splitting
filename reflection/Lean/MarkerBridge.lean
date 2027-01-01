module

public import MarkerParsing
public import PalmParsingBridge
public import CodeBridge

@[expose] public section

/-! # Inserting iid marks equivariantly without an independent seed -/

open MeasureTheory Set Filter Function
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry.Marker

open RenewalSymmetry.Segment (Piece mk_meas front drop front_meas drop_meas product
  iid finite Colors select_meas halves combine halves_iid halves_meas combine_iid
  backward backward_meas backward_twice turn turn_preserves sigma_meas relabel reflected
  offset accumulated acc_step offset_step offset_zero offset_mono cover stitch stitch_point
  stitch_meas stitch_roll stitch_pos duration duration_meas mirror )


open RenewalSymmetry.Palm
open RenewalSymmetry.Palm.Line (view renewal parsing_bridge)
open UniversalPoisson.Codes
open RenewalSymmetry.Segment (marked reflected_involutive duration_reflected)
variable {E : Type*} [MeasurableSpace E] [StandardBorelSpace E]
  {μ : Measure E} [IsProbabilityMeasure μ] {L R : Set E} {len : E → ℝ}

def totals (μ : Measure E) (L R : Set E) (len : E → ℝ) := (law μ L R).map (duration len)

theorem to_totals (c : Colors μ L R) (h : Measurable len) (ac : μ.map len ≪ volume)
    (hp : ∀ᵐ x ∂μ, 0 < len x) (ht : mean μ len ≠ ∞) :
    Nonempty (Bridge (view len id) (view Prod.fst id)
      (renewal μ len) (renewal ((totals μ L R len).prod unitLaw) Prod.fst)) := by
  let := law_prob c
  let P := totals μ L R len
  have t : MeasurePreserving (duration len) (law μ L R) P := ⟨duration_meas h,rfl⟩
  have : IsProbabilityMeasure P := by
    constructor
    rw [← t.map_eq,Measure.map_apply t.measurable .univ,preimage_univ,measure_univ]
  have hn : NullSingletonClass P := ⟨fun x => duration_density h ac L R (measure_singleton x)⟩
  have a := parsing c
  have pos : ∀ᵐ x ∂P, 0 < x := by
    rw [← t.map_eq, ae_map_iff t.measurable.aemeasurable measurableSet_Ioi]
    exact a.positive_duration h hp
  obtain ⟨b⟩ := parsing_bridge a h hp ht (fun _ => rfl)
  obtain ⟨e⟩ := compress c h ac
  have mp : MeasurePreserving (reflected id) (law μ L R) (law μ L R) := backward_preserves c
  exact ⟨b.trans (e.stationary (duration_meas h) mp
    (duration_reflected (fun _ => rfl)) (reflected_involutive (fun _ => rfl))
    t.map_eq hn pos)⟩

theorem mark (P : Measure ℝ) [IsProbabilityMeasure P] (ac : P ≪ volume)
    (hp : ∀ᵐ x ∂P, 0 < x) (ht : mean P id ≠ ∞) :
    Nonempty (Bridge (view id id) (view Prod.fst id)
      (renewal P id) (renewal (P.prod unitLaw) Prod.fst)) := by
  have : NullSingletonClass P := ⟨fun x => ac (measure_singleton x)⟩
  obtain ⟨A,B,c⟩ := split_exists P
  have p : MeasurePreserving Prod.fst (P.prod unitLaw) P := measurePreserving_fst
  have e : totals (P.prod unitLaw) (marked A) (marked B) Prod.fst = totals P A B id := by
    have m : MeasurePreserving (duration id) (law P A B) (totals P A B id) :=
      ⟨duration_meas measurable_id,rfl⟩
    exact (m.comp (relabel_law c p)).map_eq
  have z : mean (P.prod unitLaw) Prod.fst = mean P id :=
    p.lintegral_comp ENNReal.measurable_ofReal
  obtain ⟨b⟩ := to_totals c measurable_id (by rwa [Measure.map_id]) hp ht
  have a := to_totals c.marked measurable_fst (by rwa [p.map_eq])
    (p.quasiMeasurePreserving.ae hp) (z ▸ ht)
  rw [e] at a
  exact ⟨b.trans a.some.symm⟩

end RenewalSymmetry.Marker
