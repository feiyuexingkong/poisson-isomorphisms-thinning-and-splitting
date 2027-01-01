module

public import FrameCoordinates

@[expose] public section

/-! # Isometries acting on locally finite configurations -/
open Set Function Metric Bornology MeasureTheory
open scoped NNReal
noncomputable section
namespace UniversalPoisson.Config
open Frames

variable {E : Type*} [MetricSpace E] {d : ℕ}

theorem isometry_preimage (g : E ≃ᵢ E) {A : Set E} (b : IsBounded A) :
    IsBounded (g ⁻¹' A) := by
  cases isEmpty_or_nonempty E with
  | inl e =>
    rw [eq_empty_of_isEmpty (g ⁻¹' A)]
    exact isBounded_empty
  | inr e =>
    obtain ⟨o⟩ := e
    obtain ⟨r,hr⟩ := (isBounded_iff_subset_closedBall (g o)).mp b
    refine (isBounded_iff_subset_closedBall o).mpr ⟨r,fun x hx => mem_closedBall.mpr ?_⟩
    rw [← g.isometry.dist_eq x o]
    exact mem_closedBall.mp (hr hx)

def carry (g : E ≃ᵢ E) (x : Config E) : Config E where
  pts := g '' x.pts
  locallyFinite B hb := by
    have a := x.locallyFinite _ (isometry_preimage g hb)
    exact (a.image g).subset (by
      rintro _ ⟨⟨z,hz,rfl⟩,hg⟩
      exact ⟨z,⟨hz,hg⟩,rfl⟩)

theorem carry_mem (g : E ≃ᵢ E) (x : Config E) (z : E) :
    g z ∈ (carry g x).pts ↔ z ∈ x.pts :=
  g.injective.mem_set_image

theorem carry_symm (g : E ≃ᵢ E) (x : Config E) : carry g.symm (carry g x) = x := by
  apply Config.ext
  ext z
  simpa only [IsometryEquiv.symm_apply_apply] using
    ((carry_mem g.symm (carry g x) (g z)).trans (carry_mem g x z))

theorem carry_cut (g : E ≃ᵢ E) (A : Set E) (x : Config E) :
    cut A (carry g x) = carry g (cut (g ⁻¹' A) x) :=
  Config.ext (image_inter_preimage g x.pts A).symm

variable [MeasurableSpace E] [StandardBorelSpace E] [SecondCountableTopology E]
    [OpensMeasurableSpace E]

theorem carry_meas {T : Type*} [MeasurableSpace T] {g : T → E ≃ᵢ E} {x : T → Config E}
    (m : Measurable (fun p : T × E => g p.1 p.2)) (n : Measurable x) :
    Measurable (fun t => carry (g t) (x t)) := by
  apply measurable_generateFrom (s := generators E)
  rintro _ ⟨B,hb,_,rfl⟩
  have e : (fun t => carry (g t) (x t)) ⁻¹' miss B =
      {t | ∃ z ∈ (x t).pts, g t z ∈ B}ᶜ := by
    ext t
    rw [mem_preimage,in_miss,eq_empty_iff_forall_notMem]
    refine ⟨?_,?_⟩
    · rintro h ⟨z,hz,hg⟩
      exact h _ ⟨⟨z,hz,rfl⟩,hg⟩
    · rintro h _ ⟨⟨z,hz,rfl⟩,hg⟩
      exact h ⟨z,hz,hg⟩
  rw [e]
  exact (point_exists (P := fun z => g z.1 z.2 ∈ B) n (hb.preimage m)).compl

theorem volume_iso (g : Space d ≃ᵢ Space d) : MeasurePreserving g := by
  have e : ⇑g = (fun z => g 0 + z) ∘ linear g := by
    funext z
    simpa only [zero_add,comp_apply] using affine g 0 z
  rw [e]
  exact (measurePreserving_add_left volume (g 0)).comp (linear g).measurePreserving

theorem invariant {μ : Measure (Process d)} {r : ℝ≥0}
    (P : Poisson volume r μ) (g : Space d ≃ᵢ Space d) :
    MeasurePreserving (carry g) μ μ := by
  have := P.prob
  have m : Measurable (carry g) :=
    carry_meas (g := fun _ => g) (g.continuous.measurable.comp measurable_snd) measurable_id
  refine ⟨m,law_ext fun B hb bb => ?_⟩
  have e : carry g ⁻¹' miss B = miss (g ⁻¹' B) := by
    ext x
    simp only [mem_preimage,in_miss,carry]
    rw [← image_inter_preimage, image_eq_empty]
  rw [Measure.map_apply m (measurable_miss hb bb),e,
    P.avoid (hb.preimage g.continuous.measurable) (isometry_preimage g bb),
    P.avoid hb bb,measureReal_def,(volume_iso g).measure_preimage hb.nullMeasurableSet]
  rfl

end UniversalPoisson.Config
