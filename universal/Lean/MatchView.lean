module

public import WithPacket
public import MatchRewrite

@[expose] public section

/-! # Invariance of a local observation and its law -/
open Set Function Metric MeasureTheory Filter Bornology
open scoped NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Local
open Config Sites Clusters Levels Frames Codes UniversalPoisson.Tree UniversalPoisson.Tree.Forest

variable {d : ℕ} [NeZero d] {r b : ℝ≥0} {μ ν : Measure (Process d)}

open Voronoi

variable {g : Space d ≃ᵢ Space d} {x x' y y' a a' : Process d} {c z : Space d}
  {B R : ℝ}

omit [NeZero d] in
theorem Match.sameCell (m : Match g R x x') (hb : 0 < B) (t : Certified x.pts c B)
    (h : 2*B + dist c 0 ≤ R) :
    g ⁻¹' cell x' (g c) = cell x c := by
  have e : carry g (carry g.symm x') = x' := carry_symm g.symm _
  conv_lhs => rw [← e,cell_image]
  symm
  apply local_cell hb t
  intro z hz
  rw [m z (by linarith [dist_triangle z c 0])]
  simpa only [IsometryEquiv.symm_apply_apply] using (carry_mem g.symm x' (g z)).symm

theorem Match.viewing (m : Match g R x x') (hc : c ∈ (centers x).pts)
    (l : 47 + dist c 0 ≤ R)
    (e : g ⁻¹' cell (centers x') (g c) = cell (centers x) c) (v : Process d) :
    view (desk x' (g c)) (carry g v) = view (desk x c) v := by
  change carry _ (cut (cell (centers x') (g c)) (carry g v)) =
    carry _ (cut (cell (centers x) c) v)
  rw [carry_cut,e]
  apply Config.ext
  change coords (g c) (attached (core x', g c)) '' (g '' _) =
    coords c (attached (core x,c)) '' _
  rw [image_image]
  exact congrArg (fun f => f '' (cut (cell (centers x) c) v).pts)
    (funext (coords_cov g (m.frame hc l).1 c))

variable [IsProbabilityMeasure ν]

omit [NeZero d] in
theorem individual {f : Descriptor d → Process d → Process d}
    (a : Measurable (uncurry f)) (t : Descriptor d) : Measurable (f t) :=
  a.comp measurable_prodMk_left

theorem Match.transport (Q : Poisson volume b ν) (m : Match g R x x')
    (hc : c ∈ (centers x).pts) (l : 47 + dist c 0 ≤ R)
    (e : g ⁻¹' cell (centers x') (g c) = cell (centers x) c) (u : ℝ) :
    unveil ν (desk x' (g c)) u = unveil ν (desk x c) u := by
  have s : shape ν (observation d).measurable (desk x' (g c)) =
      shape ν (observation d).measurable (desk x c) := by
    apply Subtype.ext
    change ν.map (view (desk x' (g c))) = ν.map (view (desk x c))
    have v : Measurable (view (desk x' (g c))) := individual (f := view) view_meas _
    have j := invariant Q g
    conv_lhs => rw [← j.map_eq,Measure.map_map v j.measurable]
    exact congrArg (fun f => ν.map f) (funext (m.viewing hc l e))
  rw [unveil,unveil,s]

end UniversalPoisson.Local
