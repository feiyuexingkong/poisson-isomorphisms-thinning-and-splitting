module

public import RigidMotion
public import SiteChance

@[expose] public section

/-! # Isometry covariance of the actual centers, frames and local mark codes -/
open Set Function Metric MeasureTheory
open scoped NNReal
noncomputable section
namespace UniversalPoisson.Clusters
open Config Frames Sites

variable {d : ℕ} [NeZero d] (g : Space d ≃ᵢ Space d) {x : Process d} {c z : Space d}

omit [NeZero d] in
theorem core_image (x : Process d) : core (carry g x) = carry g (core x) := by
  apply Config.ext
  ext y
  obtain ⟨v,rfl⟩ := g.surjective y
  rw [carry_mem]
  constructor
  · rintro ⟨h,w,hw,n,b⟩
    obtain ⟨u,rfl⟩ := g.surjective w
    rw [g.isometry.dist_eq] at b
    exact ⟨(carry_mem g _ _).mp h,u,(carry_mem g _ _).mp hw,ne_of_apply_ne _ n,b⟩
  · rintro ⟨h,w,hw,n,b⟩
    exact ⟨(carry_mem g _ _).mpr h,g w,(carry_mem g _ _).mpr hw,g.injective.ne n,
      (g.isometry.dist_eq _ _).trans_lt b⟩

theorem occupied_image (a : (rule d).occupied x.pts c z) :
    (rule d).occupied (carry g x).pts (g c) (g z) := by
  obtain ⟨⟨p,hp,rfl⟩,hz,hg⟩ := a
  have b : Recognized (core (carry g x)).pts (g ∘ p) := by
    rw [core_image]
    exact hp.image g
  refine ⟨⟨_,b,center_image g p⟩,
    mem_ball.mpr ((g.isometry.dist_eq _ _).trans_lt (mem_ball.mp hz)),?_⟩
  have e : g ⁻¹' guard (g (center p)) = guard (center p) := by
    ext y
    simp only [Sites.guard,mem_preimage,mem_ball,g.isometry.dist_eq]
  change g '' x.pts ∩ _ = _
  rw [← image_inter_preimage,e,hg,image_singleton]

theorem active_image (x : Process d) :
    (realized d).active (carry g x) = carry g ((realized d).active x) := by
  apply Config.ext
  ext y
  obtain ⟨v,rfl⟩ := g.surjective y
  rw [carry_mem,(realized d).in_active,(realized d).in_active]
  constructor
  · rintro ⟨w,hw⟩
    have a := occupied_image g.symm hw
    rw [carry_symm,g.symm_apply_apply] at a
    exact ⟨_,a⟩
  · rintro ⟨w,hw⟩
    exact ⟨_,occupied_image g hw⟩

theorem frame_image (h : c ∈ ((realized d).active x).pts) :
    (attached (core (carry g x),g c)).val = linear g ∘ (attached (core x,c)).val := by
  obtain ⟨z,⟨⟨p,a,rfl⟩,_,_⟩⟩ := (realized d).in_active.mp h
  have b : Recognized (core (carry g x)).pts (g ∘ p) := by
    rw [core_image]
    exact a.image g
  rw [← center_image,attached_eq b,attached_eq (x := core x) a,edges_map]

theorem mark_image (h : c ∈ ((realized d).active x).pts) :
    (codec d).encode (core (carry g x),g c) ((realized d).holder (carry g x,g c)) =
      (codec d).encode (core x,c) ((realized d).holder (x,c)) := by
  rw [(realized d).holder_eq (occupied_image g ((realized d).holder_occupied h))]
  exact encode_cov measurable_snd attached_meas g (s := (core x,c))
    (t := (core (carry g x),g c)) rfl (frame_image g h) _

theorem replacement_image (h : c ∈ ((realized d).active x).pts) (u : ℝ) :
    (codec d).sample (core (carry g x),g c) u = g ((codec d).sample (core x,c) u) :=
  sample_cov measurable_snd attached_meas g (s := (core x,c))
    (t := (core (carry g x),g c)) rfl (frame_image g h) _

theorem hit_image (o : Space d) : carry g ⁻¹' hit (g o) = hit o := by
  ext x
  change (∃ c ∈ ((realized d).active (carry g x)).pts, dist c (g o) < 1/2) ↔ _
  rw [active_image]
  constructor
  · rintro ⟨_,⟨v,hv,rfl⟩,h⟩
    rw [g.isometry.dist_eq] at h
    exact ⟨v,hv,h⟩
  · rintro ⟨v,hv,h⟩
    exact ⟨g v,(carry_mem g _ _).mpr hv,by rwa [g.isometry.dist_eq]⟩

theorem hit_stationary {μ : Measure (Process d)} {r : ℝ≥0}
    (P : Poisson volume r μ) (o : Space d) :
    μ (hit o) = μ (hit 0) := by
  let f := IsometryEquiv.addLeft o
  have e := (invariant P f).measure_preimage (hit_meas (f 0)).nullMeasurableSet
  rw [hit_image,show f 0 = o from add_zero _] at e
  exact e.symm

end UniversalPoisson.Clusters
