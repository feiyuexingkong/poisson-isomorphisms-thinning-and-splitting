module

public import FixedScale
public import AsymptoticCount

@[expose] public section

/-! # Components above a fixed lower cutoff -/
open MeasureTheory Set Filter Function Real
open scoped Topology
noncomputable section
namespace FinitePoissonSplitting
namespace Oscillation


variable {t : ℝ}

lemma fixed_bounds (p : ThresholdRoot t) :
    ∃ A₀ : ℝ, 1000000000 ≤ A₀ ∧
      ∀ A ≥ A₀, Bounds t (fun y => y^2) (fun δ => δ^2) (fixed t A) := by
  obtain ⟨A₀,it,tail⟩ := initial p
  refine ⟨A₀,it,?_⟩
  intro A hA u v w z b
  obtain ⟨β,η,M,h⟩ := b.uniform p (f := fun _ => 1) continuousAt_const rfl
  filter_upwards [eventually_mem_nhdsWithin,tail A hA M,bound_large b.pos (max A M),
    (gt_mem_nhds h.radius : ∀ᶠ δ in 𝓝 (0:ℝ), δ < η).filter_mono nhdsWithin_le_nhds]
    with δ d init la de
  change 0 < δ at d
  have pv := b.pos.trans b.uv
  have pw := pv.trans b.mid
  have pz := pw.trans b.wz
  have lo := bound_order d b.pos b.uv.le
  have mid := bound_order d pv b.mid.le
  have hi := bound_order d pw b.wz.le
  have ord := lo.trans (mid.trans hi)
  have am := (le_max_right A M).trans la
  have aa := (le_max_left A M).trans la
  have c : t-δ ∈ Icc (t-η) t := ⟨by linarith,by linarith⟩
  have pc : 0 ≤ t-δ := by linarith [h.near]
  have near (x : ℝ) (_ : x ∈ Icc (bound δ u) (bound δ z)) :
      0*x+(t-δ) ∈ Icc (t-η) t := by simpa using c
  have agree (x : ℝ) (hx : x ∈ Icc (bound δ u) (bound δ z)) :
      x ∈ fixed t A δ ↔ Feasible x (0*x+(t-δ)) := by
    rw [zero_mul,zero_add]
    exact ⟨And.right,fun e => ⟨aa.trans hx.1,e⟩⟩
  have pre (x : ℝ) (hx : x ∈ fixed t A δ) (y : ℝ) (xy : x ≤ y) (ly : y < bound δ u) :
      y ∈ fixed t A δ := by
    refine ⟨hx.1.trans xy,?_⟩
    rcases le_total y M with l|l
    · exact init y ⟨hx.1.trans xy,l⟩
    exact (h.test y l _ c (δ*√y) (by ring)).below (scaled_le d b.pos ly.le)
  have post (x : ℝ) (hx : x ∈ fixed t A δ) (lx : bound δ z < x) (y : ℝ) (_ : x ≤ y) :
      y ∈ fixed t A δ := by
    have a := am.trans (ord.trans lx.le)
    exact False.elim ((h.test x a _ c (δ*√x) (by ring)).above (le_scaled d pz lx.le) hx.2)
  obtain ⟨fin,up⟩ := h.upper p le_rfl pc am ord near agree pre post
  have inner (x : ℝ) (hx : x ∈ Icc (bound δ v) (bound δ w)) :
      ∃ r ∈ Icc v w, r*(1:ℝ) = (t-(0*x+(t-δ)))*√x :=
    ⟨δ*√x,⟨le_scaled d pv hx.1,scaled_le d pw hx.2⟩,by ring⟩
  have sub := Icc_subset_Icc lo hi
  have down := h.lower p le_rfl pc (am.trans lo) mid
    (fun x hx => near x (sub hx)) (fun x hx => agree x (sub hx)) inner fin
  refine ⟨fin,?_,?_⟩
  · have r := mul_le_mul_of_nonneg_right down (sq_nonneg δ)
    rw [sub_mul,bound_width d] at r
    exact r
  have r := mul_le_mul_of_nonneg_right up (sq_nonneg δ)
  rw [add_mul,bound_width d] at r
  exact r

end Oscillation
end FinitePoissonSplitting
