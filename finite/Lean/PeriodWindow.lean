module

public import PhaseTests

@[expose] public section

/-! # Affine paths through lattice periods -/
open MeasureTheory Set Filter Function Real
open scoped Topology
noncomputable section
namespace FinitePoissonSplitting
namespace Oscillation


variable {t u v w z β η A θ c L H : ℝ} {f : ℝ → ℝ}

def period (θ c x : ℝ) := kappa x (θ*x+c)

lemma UniformTests.window (h : UniformTests f t u v w z β η A) (p : ThresholdRoot t)
    (pθ : 0 ≤ θ) (pc : 0 ≤ c) (hl : A ≤ L) (ord : L ≤ H)
    (near : ∀ x ∈ Icc L H, θ*x+c ∈ Icc (t-η) t) : Window (period θ c) L H := by
  have pa (x : ℝ) (hx : x ∈ Icc L H) : 0 < x := by linarith [h.init,hx.1]
  have pb (x : ℝ) (hx : x ∈ Icc L H) : 0 < θ*x+c := by linarith [(near x hx).1,h.near]
  have d (x : ℝ) (hx : x ∈ Icc L H) : 1 < 1+(θ*x+c)/x :=
    lt_add_of_pos_right _ (div_pos (pb x hx) (pa x hx))
  refine ⟨by linarith [h.init],ord,?_,?_,?_⟩
  · intro x hx
    have l := d x hx
    have m := kappa_bounds (pa x hx) (pb x hx)
    have e := log_le_sub_one_of_pos (show 0 < 1+(θ*x+c)/x by linarith)
    unfold period
    refine ⟨(le_div_iff₀ (log_pos l)).mpr ?_,by linarith [p.bounds.2,(near x hx).2]⟩
    have q := mul_le_mul_of_nonneg_left e (pa x hx).le
    rw [add_sub_cancel_left,mul_div_cancel₀ _ (pa x hx).ne'] at q
    exact q
  · intro x hx
    have m := d x hx
    have j : 0 < 1+(θ*x+c)/x := by linarith
    have u : 0 < x := pa x hx
    have l := log_pos m
    unfold period kappa
    fun_prop (disch := first | exact l.ne' | exact u.ne' | exact j.ne')
  intro x hx y hy xy
  have dx := d x hx
  have dy := d y hy
  have e : (θ*y+c)/y ≤ (θ*x+c)/x := by
    rw [div_le_div_iff₀ (pa y hy) (pa x hx)]
    nlinarith [mul_le_mul_of_nonneg_left xy pc]
  exact div_le_div₀ (pb y hy).le
    (add_le_add_left (mul_le_mul_of_nonneg_left xy pθ) _)
    (log_pos dy) (log_le_log (by linarith) (by linarith))


variable {s : Set ℝ}

lemma UniformTests.upper (h : UniformTests f t u v w z β η A) (p : ThresholdRoot t)
    (pθ : 0 ≤ θ) (pc : 0 ≤ c) (hl : A ≤ L) (ord : L ≤ H)
    (near : ∀ x ∈ Icc L H, θ*x+c ∈ Icc (t-η) t)
    (agree : ∀ x ∈ Icc L H, x ∈ s ↔ Feasible x (θ*x+c))
    (pre : ∀ x ∈ s, ∀ y, x ≤ y → y < L → y ∈ s)
    (post : ∀ x ∈ s, H < x → ∀ y ≥ x, y ∈ s) :
    (components s).Finite ∧ (count s : ℝ) ≤ H-L+6 := by
  have W := h.window p pθ pc hl ord near
  refine W.upper (fun x hx _ _ _ ly y hy => pre x hx y hy.1 (hy.2.trans_lt ly))
    (fun x hx _ _ _ rx y hy => post x hx rx y hy.1) ?_
  intro x hx y hy _ sy _ ey a ha
  have ra : a ∈ Icc L H := ⟨hx.1.trans ha.1,ha.2.trans hy.2⟩
  have eq : cutoff a (θ*a+c) = cutoff y (θ*y+c) :=
    le_antisymm (Nat.floor_mono (W.mono ra hy ha.2))
      (ey ▸ Nat.floor_mono (W.mono hx ra ha.1) :
        ⌊period θ c y⌋₊ ≤ ⌊period θ c a⌋₊)
  have q : 0 ≤ V y (θ*y+c) := (h.crit y (hl.trans hy.1) _ (near y hy)).mp
    ((agree y hy).mp sy)
  apply (agree a ra).mpr
  apply (h.crit a (hl.trans ra.1) _ (near a ra)).mpr
  rcases ha.2.eq_or_lt with rfl|lt
  · exact q
  exact q.trans (V_affine_decreases (h.init.trans (hl.trans ra.1)) lt pθ pc
    (h.near.trans (near a ra).1) (by linarith [(near y hy).2,p.bounds.2]) eq).le

lemma UniformTests.lower (h : UniformTests f t u v w z β η A) (p : ThresholdRoot t)
    (pθ : 0 ≤ θ) (pc : 0 ≤ c) (hl : A ≤ L) (ord : L ≤ H)
    (near : ∀ x ∈ Icc L H, θ*x+c ∈ Icc (t-η) t)
    (agree : ∀ x ∈ Icc L H, x ∈ s ↔ Feasible x (θ*x+c))
    (inner : ∀ x ∈ Icc L H, ∃ d ∈ Icc v w, d*f (θ*x+c) = (t-(θ*x+c))*√x)
    (fin : (components s).Finite) : H-L-6 ≤ (count s : ℝ) := by
  apply (h.window p pθ pc hl ord near).lower fin h.low h.high
  · intro x hx n eq
    obtain ⟨d,hd,ed⟩ := inner x hx
    apply (agree x hx).mpr
    apply (h.test x (hl.trans hx.1) _ (near x hx) d ed).onset hd.2
    change period θ c x - (⌊period θ c x⌋₊:ℝ) = 0
    rw [eq,Nat.floor_natCast,sub_self]
  intro x hx n eq y
  obtain ⟨d,hd,ed⟩ := inner x hx
  apply (h.test x (hl.trans hx.1) _ (near x hx) d ed).offset hd.1 _ ((agree x hx).mp y)
  change period θ c x - (⌊period θ c x⌋₊:ℝ) = β
  have l : 0 ≤ (n:ℝ)+β := add_nonneg (Nat.cast_nonneg _) h.low.le
  have e : ⌊(n:ℝ)+β⌋₊ = n := (Nat.floor_eq_iff l).mpr
    ⟨by linarith [h.low],by linarith [h.high]⟩
  rw [eq,e];ring

end Oscillation
end FinitePoissonSplitting
