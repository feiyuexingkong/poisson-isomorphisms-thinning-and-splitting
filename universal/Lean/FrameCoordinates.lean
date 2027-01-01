module

public import Orthonormal
public import PointQuantifiers

@[expose] public section

/-!
# Moving to coordinates attached to a center and an ordered frame
-/
open MeasureTheory Set Function Metric InnerProductSpace
open scoped RealInnerProductSpace
noncomputable section
namespace UniversalPoisson.Frames

variable {d : ℕ}

def linear (f : Space d ≃ᵢ Space d) : Space d ≃ₗᵢ[ℝ] Space d :=
  f.toRealAffineIsometryEquiv.linearIsometryEquiv

theorem difference (f : Space d ≃ᵢ Space d) (x y : Space d) :
    f x - f y = linear f (x - y) :=
  (f.toRealAffineIsometryEquiv.map_vsub x y).symm

theorem affine (f : Space d ≃ᵢ Space d) (x v : Space d) :
    f (x + v) = f x + linear f v := by
  have h := difference f (x+v) x
  rw [add_sub_cancel_left] at h
  exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)

def coords (c : Space d) (v : Frame d) : Space d ≃ᵢ Space d :=
  (IsometryEquiv.subRight c).trans (basis v).repr.toIsometryEquiv

theorem coords_apply (c : Space d) (v : Frame d) (x : Space d) :
    coords c v x = (basis v).repr (x - c) := rfl

theorem coords_center (c : Space d) (v : Frame d) : coords c v c = 0 := by
  rw [coords_apply,sub_self,map_zero]

theorem coords_mp (c : Space d) (v : Frame d) : MeasurePreserving (coords c v) :=
  (basis v).repr.measurePreserving.comp (measurePreserving_sub_right volume c)

theorem coords_cov (f : Space d ≃ᵢ Space d) {v w : Frame d}
    (h : w.val = linear f ∘ v.val) (c x : Space d) :
    coords (f c) w (f x) = coords c v x := by
  ext i
  rw [coords_apply,coords_apply,difference,OrthonormalBasis.repr_apply_apply,
    OrthonormalBasis.repr_apply_apply,basis_cov (linear f) h,(linear f).inner_map_map]

theorem coords_meas {T : Type*} [MeasurableSpace T] {c x : T → Space d} {v : T → Frame d}
    (mc : Measurable c) (mv : Measurable v) (mx : Measurable x) :
    Measurable (fun t => coords (c t) (v t) (x t)) := by
  suffices m : Measurable (fun t => (coords (c t) (v t) (x t)).ofLp) from
    (WithLp.measurable_toLp 2 (Fin d → ℝ)).comp m
  apply measurable_pi_iff.mpr
  intro i
  simp only [coords_apply,OrthonormalBasis.repr_apply_apply]
  exact continuous_inner.measurable.comp (((basis_meas i).comp mv).prodMk (mx.sub mc))

theorem inverse_meas {T E : Type*} [MeasurableSpace T] [StandardBorelSpace T]
    [MetricSpace E] [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    {f : T → E ≃ᵢ E} (mf : Measurable (fun p : T × E => f p.1 p.2)) :
    Measurable (fun p : T × E => (f p.1).symm p.2) := by
  let R (p : T × E) (x : E) := f p.1 x = p.2
  obtain ⟨g,mg,hg⟩ := pick_unique (R := R)
    (measurableSet_eq_fun (mf.comp (measurable_fst.fst.prodMk measurable_snd)) measurable_fst.snd)
    (fun p _ _ hx hy => (f p.1).injective (hx.trans hy.symm))
  have e : g = (fun p : T × E => (f p.1).symm p.2) :=
    funext fun p => hg p _ ((f p.1).apply_symm_apply p.2)
  rwa [← e]

end UniversalPoisson.Frames
