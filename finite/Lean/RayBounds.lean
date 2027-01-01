module

public import RayScale
public import AsymptoticCount

@[expose] public section

/-! # Components for every sufficiently small positive split ratio -/
open MeasureTheory Set Filter Function Real
open scoped Topology
noncomputable section
namespace FinitePoissonSplitting
namespace Oscillation


variable {t θ x u v w z β η A : ℝ}

lemma ray_log (h : x ∈ ray θ) : log (1+1/θ) ≤ x := by
  obtain ⟨F,G,_,s⟩ := h.2.split uniformInterval
  have := process_probability uniformInterval (add_pos s.ma s.mb).le
  exact s.ray_lower

lemma small_ray (p : ThresholdRoot t) (h : UniformTests (multiplier t) t u v w z β η A) :
    ∀ᶠ θ : ℝ in 𝓝[>] 0, 0 < θ ∧ θ ≤ 1 ∧ A ≤ endpoint t θ z ∧
      t-η ≤ θ*endpoint t θ z ∧
      (∀ x ∈ ray θ, A ≤ x ∧ t-η ≤ θ*x) ∧
      (∀ x ≥ endpoint t θ z, t ≤ θ*x → x ∈ ray θ) := by
  obtain ⟨C,_,ex⟩ := p.below_limit uniformInterval η h.radius
  obtain ⟨E,_,inc⟩ := p.full_range uniformInterval
  let M := max A (max C E)
  have am : A ≤ M := le_max_left .. 
  have q : ∀ᶠ θ : ℝ in 𝓝[>] 0, z*step t θ / t < η := by
    have j := ((step_zero t).const_mul z).div_const t
    simpa using j.eventually (gt_mem_nhds (show z*0/t < η by simpa using h.radius))
  have s : ∀ᶠ θ : ℝ in 𝓝[>] 0, θ*M < 1 ∧ exp M * θ < 1 ∧ θ < 1 := by
    apply Eventually.filter_mono nhdsWithin_le_nhds
    exact ((ContinuousAt.eventually_lt (f := fun θ => θ*M) (g := fun _ => 1)
      (by fun_prop) continuousAt_const (by simp))).and
      (((ContinuousAt.eventually_lt (f := fun θ => exp M * θ) (g := fun _ => 1)
        (by fun_prop) continuousAt_const (by simp))).and (gt_mem_nhds zero_lt_one))
  filter_upwards [eventually_mem_nhdsWithin,q,s] with θ pθ q' s'
  change 0 < θ at pθ
  have j : t-η ≤ θ*endpoint t θ z := by rw [endpoint_mul p.pos pθ];linarith
  have k : M ≤ endpoint t θ z := le_of_mul_le_mul_left (by linarith [h.near,s'.1]) pθ
  refine ⟨pθ,s'.2.2.le,am.trans k,j,?_,?_⟩
  · intro x e
    have l : M ≤ x := by
      apply le_trans _ (ray_log e)
      apply le_of_lt
      rw [lt_log_iff_exp_lt (by positivity)]
      linarith [(lt_div_iff₀ pθ).mpr s'.2.1]
    refine ⟨am.trans l,le_of_not_gt fun bad => ?_⟩
    exact ex x ((le_trans (le_max_left C E) (le_max_right ..)).trans l)
      _ (mul_pos pθ e.1) bad.le e.2
  intro x hx l
  have y := k.trans hx
  have px : 0 < x := by linarith [h.init]
  exact ⟨px,inc x ((le_trans (le_max_right C E) (le_max_right ..)).trans y) _
    ⟨l,by nlinarith [s'.2.2]⟩⟩


lemma ray_bounds (p : ThresholdRoot t) : Bounds t id (step t) ray := by
  intro u v w z b
  have cm : ContinuousAt (multiplier t) t := by unfold multiplier;fun_prop
  obtain ⟨β,η,A,h⟩ := b.uniform p cm (multiplier_one p.pos)
  filter_upwards [small_ray p h] with θ small
  obtain ⟨pθ,_,la,lb,prior,after⟩ := small
  have eo := fun {u v : ℝ} (l : u ≤ v) => endpoint_order p.pos pθ l
  have lo := eo b.wz.le
  have hi := eo b.uv.le
  have mid := eo b.mid.le
  have ord := lo.trans (mid.trans hi)
  have near (x : ℝ) (hx : x ∈ Icc (endpoint t θ z) (endpoint t θ u)) :
      θ*x+0 ∈ Icc (t-η) t := by
    rw [add_zero]
    refine ⟨lb.trans (mul_le_mul_of_nonneg_left hx.1 pθ.le),
      (mul_le_mul_of_nonneg_left hx.2 pθ.le).trans ?_⟩
    rw [endpoint_mul p.pos pθ]
    exact sub_le_self _ (div_nonneg (mul_pos b.pos (step_pos p.pos pθ)).le p.pos.le)
  have agree (x : ℝ) (hx : x ∈ Icc (endpoint t θ z) (endpoint t θ u)) :
      x ∈ ray θ ↔ Feasible x (θ*x+0) := by
    rw [add_zero]
    exact ⟨And.right,fun e => ⟨by linarith [h.init,hx.1],e⟩⟩
  have pre (x : ℝ) (hx : x ∈ ray θ) (y : ℝ) (xy : x ≤ y) (ly : y < endpoint t θ z) :
      y ∈ ray θ := by
    obtain ⟨ax,bx⟩ := prior x hx
    have xl := xy.trans ly.le
    have ux := (mul_le_mul_of_nonneg_left (xl.trans ord) pθ.le)
    rw [endpoint_mul p.pos pθ] at ux
    have mx : θ*x ≤ t := ux.trans
      (sub_le_self _ (div_nonneg (mul_pos b.pos (step_pos p.pos pθ)).le p.pos.le))
    exact False.elim ((h.test x ax _ ⟨bx,mx⟩ _ (rescale_eq p.pos pθ x)).above
      (le_rescale p.pos pθ xl) hx.2)
  have post (x : ℝ) (_ : x ∈ ray θ) (lx : endpoint t θ u < x) (y : ℝ) (xy : x ≤ y) :
      y ∈ ray θ := by
    have q := lx.le.trans xy
    have yl := ord.trans q
    rcases le_total t (θ*y) with r|r
    · exact after y yl r
    have my := lb.trans (mul_le_mul_of_nonneg_left yl pθ.le)
    exact ⟨by linarith [h.init],(h.test y (la.trans yl) _ ⟨my,r⟩ _ (rescale_eq p.pos pθ y)).below
      (rescale_le p.pos pθ q)⟩
  obtain ⟨fin,up⟩ := h.upper p pθ.le le_rfl la ord near agree pre post
  have inner (x : ℝ) (hx : x ∈ Icc (endpoint t θ w) (endpoint t θ v)) :
      ∃ d ∈ Icc v w, d*multiplier t (θ*x+0) = (t-(θ*x+0))*√x := by
    rw [add_zero]
    exact ⟨_,⟨le_rescale p.pos pθ hx.2,rescale_le p.pos pθ hx.1⟩,rescale_eq p.pos pθ x⟩
  have sub := Icc_subset_Icc lo hi
  have down := h.lower p pθ.le le_rfl (la.trans lo) mid
    (fun x hx => near x (sub hx)) (fun x hx => agree x (sub hx)) inner fin
  have st := (step_pos p.pos pθ).le
  refine ⟨fin,?_,?_⟩
  · have r := mul_le_mul_of_nonneg_right down st
    rw [sub_mul,endpoint_width p.pos pθ] at r
    exact r
  have r := mul_le_mul_of_nonneg_right up st
  rw [add_mul,endpoint_width p.pos pθ] at r
  exact r

end Oscillation
end FinitePoissonSplitting
