module

public import LowerOpen

@[expose] public section

/-! # Uniform realization of the first interval for nearby proportions -/
open Real Filter Set
open scoped Topology
noncomputable section
namespace FinitePoissonSplitting

variable {α t u : ℝ}

lemma uniform_segment {l r : ℝ} (p : ℝ → ℝ → Prop)
    (h : ∀ t ∈ Icc l r, ∀ᶠ z : ℝ × ℝ in 𝓝 (1/2,t), p z.1 z.2) :
    ∀ᶠ α in 𝓝 (1/2:ℝ), ∀ t ∈ Icc l r, p α t := by
  let s : Set (ℝ × ℝ) := {z | p z.1 z.2}
  have hs : ({1/2} : Set ℝ) ×ˢ Icc l r ⊆ interior s := by
    rintro ⟨x,y⟩ ⟨a,b⟩
    change x = 1/2 at a
    subst x
    exact mem_interior_iff_mem_nhds.mpr (h y b)
  obtain ⟨A,B,o,_,a,b,w⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc isOpen_interior hs
  filter_upwards [o.eventually_mem (a (mem_singleton _))] with x hx
  exact fun y hy => interior_subset (w (show (x,y) ∈ A ×ˢ B from ⟨hx,b hy⟩))

lemma fraction_room (ha : α ∈ Ioo (0:ℝ) 1) (ht : 0 < t) (k : ℕ)
    (l : k * endFactor α ≤ t) :
    expTerm (α*t + (1-α)*t) k ≤ exp ((1-α)*t) * expTerm (α*t) k := by
  have b := (flip_unit ha).1
  have x := ha.1
  rw [endFactor,← mul_div_assoc,div_le_iff₀ b] at l
  have m := exp_le_exp.mpr (show 0 ≤ (1-α)*t + k*log α by linarith)
  rw [exp_zero,exp_add,exp_natCast_mul,exp_log x] at m
  rw [show α*t+(1-α)*t = t by ring,expTerm,expTerm,← mul_div_assoc,mul_pow,← mul_assoc]
  exact div_le_div_of_nonneg_right (le_mul_of_one_le_left (by positivity) m) (by positivity)

namespace Lower
lemma weak_conditions {α t u : ℝ} (h : NearBounds α) (l : 1/2 ≤ α)
    (r : UpperRoot α u) (ht : t ∈ Icc (lowerEndpoint α) u) :
    0 ≤ slack (α*t) ((1-α)*t) ∧ 0 ≤ slack ((1-α)*t) (α*t) ∧
    0 ≤ spare (α*t) ((1-α)*t) := by
  have m : 0 < t := (mul_pos (by norm_num : (0:ℝ) < 2) (endFactor_pos (flip_unit h.left))).trans_le ht.1
  have o := endFactor_strictAnti.antitoneOn (flip_unit h.left) h.left (by linarith)
  have z := ht.1
  unfold lowerEndpoint at z
  have a := fraction_room h.left m 2 (by norm_num; linarith)
  have b := fraction_room (flip_unit h.left) m 2 (by norm_num; exact z)
  rw [sub_sub_cancel] at b
  rw [p_eq,x_eq] at a b
  refine ⟨sub_nonneg.mpr a,sub_nonneg.mpr b,?_⟩
  have s := (r.test h.left m).mpr ht.2
  rw [spare,p,Lower.u,v,v,x,show α*t+(1-α)*t=t by ring]
  unfold capacityDiff at s
  linarith

theorem open_segment :
    ∀ᶠ α in 𝓝 (1/2:ℝ), ∀ t ∈ Icc (2*log 4) 6, capacityDiff α t ≤ 0 →
      OpenData (α*t) ((1-α)*t) := by
  refine uniform_segment _ ?_
  intro t ht
  by_cases e : capacityDiff (1/2) t ≤ 0
  · obtain ⟨r,s,_,_⟩ := diagonal_root
    have p : 0 < t := (mul_pos (by norm_num : (0:ℝ) < 2) (log_pos (by norm_num))).trans_le ht.1
    have b := ((half_UpperRoot s).test half_nearBounds.left p).mp e
    have a := segment (c := 1/2*t) s (by linarith [ht.1]) (by linarith)
    let f : ℝ × ℝ → ℝ := fun z => z.1*z.2
    let g : ℝ × ℝ → ℝ := fun z => (1-z.1)*z.2
    have w : Range (f (1/2,t)) (g (1/2,t)) := by
      change Range (1/2*t) ((1-1/2)*t)
      rw [show (1:ℝ)-1/2 = 1/2 by norm_num]
      exact a.range
    filter_upwards [w.near_open (f := f) (g := g) (pt := (1/2,t))
      (by unfold f; fun_prop) (by unfold g; fun_prop)] with z hz
    exact fun _ => hz
  have m : ContinuousAt (fun z : ℝ × ℝ => capacityDiff z.1 z.2) (1/2,t) := by
    unfold capacityDiff
    fun_prop
  filter_upwards [continuousAt_const.eventually_lt m (not_le.mp e)] with z hz
  exact fun v => (hz.not_ge v).elim

end Lower

theorem near_low :
    ∀ᶠ α in 𝓝 (1/2:ℝ), 1/2 ≤ α → ∀ u, UpperRoot α u →
      ∀ t ∈ Icc (lowerEndpoint α) u, Feasible (α*t) ((1-α)*t) := by
  have c : ContinuousAt upperStart (1/2) :=
    continuousAt_const.mul (endFactor_continuous half_nearBounds.left)
  have e : upperStart (1/2) < 6 := by rw [half_upperStart,log_eight_eq]; linarith [log_two_bracket.2]
  filter_upwards [near_bounds,Lower.open_segment,c.eventually_lt continuousAt_const e] with α h s b
  intro l u r t ht
  obtain ⟨v,p,_,w⟩ := h.root
  have q := r.unique h.left p
  have d := lowerEndpoint_strictMono.monotoneOn half_nearBounds.left h.left l
  rw [half_lowerEndpoint] at d
  have c₀ : 2*log 4 ≤ t := d.trans ht.1
  have m : 0 < t := (mul_pos (by norm_num : (0:ℝ) < 2) (log_pos (by norm_num))).trans_le c₀
  have z := s t ⟨c₀,by linarith [ht.2]⟩ ((r.test h.left m).mpr ht.2)
  obtain ⟨a₀,b₀,c₁⟩ := Lower.weak_conditions h l r ht
  exact Lower.Range.admits ⟨z,a₀,b₀,c₁⟩ uniformInterval

end FinitePoissonSplitting
