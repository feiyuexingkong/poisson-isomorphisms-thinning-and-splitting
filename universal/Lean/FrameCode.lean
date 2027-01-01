module

public import FrameCoordinates
public import ConcreteSlots

@[expose] public section

/-!
# A common code for the translated small balls

Only the single fixed ball at zero is coded by a quantile. Neither its
sampler nor its encoder uses the absolute location or the site number.
-/
open MeasureTheory Set Function Metric
open scoped ENNReal
noncomputable section
namespace UniversalPoisson.Frames
open Sites Codes Config

variable {d : ℕ} {T : Type*} [MeasurableSpace T] [StandardBorelSpace T]

theorem originCell (d : ℕ) : Cells volume (fun _ : Unit => inner (0 : Space d)) where
  graph := measurableSet_ball.preimage measurable_snd
  pos _ := (measure_ball_pos volume (0 : Space d) (by norm_num : (0:ℝ) < 1/4)).ne'
  finite _ := measure_ball_lt_top.ne

theorem inner_map (c : Space d) (v : Frame d) :
    (normalized volume (inner c)).map (coords c v) =
      normalized volume (inner (0 : Space d)) := by
  let g := coords c v
  have h : g ⁻¹' inner 0 = inner c := by
    ext x
    change dist (g x) 0 < 1/4 ↔ dist x c < 1/4
    rw [← coords_center c v]
    exact iff_of_eq (congrArg (fun r : ℝ => r < 1/4) (g.isometry.dist_eq x c))
  have m : MeasurableSet (inner (0 : Space d)) := measurableSet_ball
  have p := coords_mp c v
  rw [normalized,normalized,← h,Measure.map_smul _ p.measurable.aemeasurable,
    p.measure_preimage m.nullMeasurableSet,(p.restrict_preimage m).map_eq]

def transport {E : Type*} [MetricSpace E] [MeasurableSpace E] [StandardBorelSpace E]
    [Nonempty E] {μ : Measure E} {ν : T → Measure E}
    (b : Code Unit E (fun _ => μ)) (g : T → E ≃ᵢ E)
    (m : Measurable (fun p : T × E => g p.1 p.2))
    (h : ∀ t, (ν t).map (g t) = μ) : Code T E ν := by
  have n := inverse_meas (f := g) m
  refine ⟨fun t u => (g t).symm (b.sample () u),fun t x => b.encode () (g t x),
    n.comp (measurable_fst.prodMk ((b.sample_meas ()).comp measurable_snd)),
    (b.encode_meas ()).comp m,?_,?_⟩
  · intro t
    have m1 : Measurable (g t) := m.comp (measurable_const.prodMk measurable_id)
    have m2 : Measurable (g t).symm := n.comp (measurable_const.prodMk measurable_id)
    change unitLaw.map ((g t).symm ∘ b.sample ()) = _
    rw [← Measure.map_map m2 (b.sample_meas ()), b.law,← h t,Measure.map_map m2 m1]
    rw [show (⇑(g t).symm ∘ g t) = id from funext (g t).symm_apply_apply,Measure.map_id]
  · intro t
    filter_upwards [b.seed ()] with u hu
    rw [(g t).apply_symm_apply,hu]

variable [NeZero d]

def localCode {c : T → Space d} {v : T → Frame d}
    (mc : Measurable c) (mv : Measurable v) :
    Code T (Space d) (fun t => normalized volume (inner (c t))) :=
  transport (originCell d).code (fun t => coords (c t) (v t))
    (coords_meas (mc.comp measurable_fst) (mv.comp measurable_fst) measurable_snd)
    (fun t => inner_map (c t) (v t))

theorem encode_cov {c : T → Space d} {v : T → Frame d}
    (mc : Measurable c) (mv : Measurable v)
    (f : Space d ≃ᵢ Space d) {s t : T} (he : c t = f (c s))
    (hv : (v t).val = linear f ∘ (v s).val) (x : Space d) :
    (localCode mc mv).encode t (f x) = (localCode mc mv).encode s x := by
  apply congrArg ((originCell d).code.encode ())
  change coords (c t) (v t) (f x) = coords (c s) (v s) x
  rw [he,coords_cov f hv]

theorem sample_cov {c : T → Space d} {v : T → Frame d}
    (mc : Measurable c) (mv : Measurable v)
    (f : Space d ≃ᵢ Space d) {s t : T} (he : c t = f (c s))
    (hv : (v t).val = linear f ∘ (v s).val) (u : ℝ) :
    (localCode mc mv).sample t u = f ((localCode mc mv).sample s u) := by
  let z := (originCell d).code.sample () u
  change (coords (c t) (v t)).symm z = f ((coords (c s) (v s)).symm z)
  rw [he]
  apply (coords (f (c s)) (v t)).injective
  rw [IsometryEquiv.apply_symm_apply,coords_cov f hv,IsometryEquiv.apply_symm_apply]

end UniversalPoisson.Frames
