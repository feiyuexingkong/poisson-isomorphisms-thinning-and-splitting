module

public import CodeFull
public import CodeDomain

@[expose] public section

/-! # A radius one isomorphism of stationary renewal processes -/
open MeasureTheory Set Filter Function
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry.Segment

variable {E : Type*} [MeasurableSpace E]


open RenewalSymmetry.Palm RenewalSymmetry.Palm.Line UniversalPoisson.Codes
namespace Compression

variable {μ : Measure E} {s : E → ℝ} {φ : E → E} (c : Compression μ s)

lemma zip_radius (h : ∀ a, s (φ a) = s a) (inv : Involutive φ) :
    RadiusOne s Prod.fst φ id {x | c.Regular φ x} (c.zip φ) where
  rolls := fun _ hx => Regular.roll hx
  mirrors := fun _ hx => Regular.mirror hx h inv
  length := fun x _ => c.zip_len h x
  fixed := h
  shift := fun x _ => c.zip_roll φ x
  reverse := fun _ hx => c.zip_mirror h inv hx.1
  near := fun _ _ _ => c.zip_local φ

lemma unzip_radius (h : ∀ a, s (φ a) = s a) (inv : Involutive φ) :
    RadiusOne Prod.fst s id φ {x | c.Complete φ x} (c.unzip φ) where
  rolls := fun _ hx => Complete.roll hx
  mirrors := fun _ hx => Complete.mirror hx h inv
  length := fun _ hx => Complete.length hx h
  fixed := fun _ => rfl
  shift := fun x _ => c.unzip_roll φ x
  reverse := fun _ hx => Complete.unzip_mirror hx h inv
  near := fun _ _ _ => c.unzip_local φ

variable [MeasurableEq E] [IsProbabilityMeasure μ] {ν : Measure ℝ} [IsProbabilityMeasure ν]

/-- Put each uniform at its own interval. Both decisions use only the
neighbours of that same interval, even after spatial reflection. -/
def stationary (ms : Measurable s) (mf : MeasurePreserving φ μ μ)
    (h : ∀ a, s (φ a) = s a) (inv : Involutive φ) (e : μ.map s = ν)
    (hn : NullSingletonClass ν) (hp : ∀ᵐ t ∂ν, 0 < t) :
    Bridge (view s φ) (view Prod.fst id)
      (renewal μ s) (renewal (ν.prod unitLaw) Prod.fst) := by
  have p : ∀ᵐ x ∂μ, 0 < s x :=
    (show MeasurePreserving s μ ν from ⟨ms,e⟩).quasiMeasurePreserving.ae hp
  have q : ∀ᵐ z ∂ν.prod unitLaw, 0 < z.1 :=
    (show MeasurePreserving Prod.fst (ν.prod unitLaw) ν from
      measurePreserving_fst).quasiMeasurePreserving.ae hp
  have d := (c.zip_radius h inv).toOn ms measurable_fst p
    (c.regular_meas ms mf.measurable) (c.regular_ae ms mf (by rwa [e]))
    (c.zip_iid ms mf h e)
  have b := (c.unzip_radius h inv).toOn measurable_fst ms q
    (c.complete_meas ms mf.measurable) (c.complete_ae ms mf h inv e hn)
    (c.unzip_iid ms mf h e)
  refine ⟨_,_,_,_,d,b,?_,?_⟩
  · filter_upwards [d.full] with x hx
    exact Prod.ext ((show c.Regular φ x.1 from hx.2).unzip_zip h inv) rfl
  filter_upwards [b.full] with x hx
  exact Prod.ext (show c.zip φ (c.unzip φ x.1) = x.1 from hx.2.2) rfl

end Compression

end RenewalSymmetry.Segment
