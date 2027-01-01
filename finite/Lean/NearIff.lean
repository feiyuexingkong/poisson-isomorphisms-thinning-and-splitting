module

public import NearLow
public import TiltOpen
public import TiltLayers

@[expose] public section

/-!
# Exact intervals for all proportions sufficiently close to one half

The large comparable-rate theorem gives an open overlap at total
six, so no addition or limiting operation on the maps is needed.
-/
open Real Filter Set
open scoped Topology
noncomputable section
namespace FinitePoissonSplitting

variable {α t u : ℝ}

lemma three_from_smaller (l : 1/2 ≤ α) (u : α ≤ 1001/2001)
    (p : 0 < t) (b : 3 ≤ (1-α)*t) : Feasible (α*t) ((1-α)*t) := by
  have lo := mul_le_mul_of_nonneg_right l p.le
  have hi := mul_le_mul_of_nonneg_right u p.le
  exact comparable_split uniformInterval ⟨by linarith,b,by linarith,by linarith⟩

lemma tilt_admits (l : 1/2 ≤ α) (h : NearBounds α) (ht : upperStart α ≤ t)
    (d : Tilt.OpenData ((1-α)*t) (α*t)) : Feasible (α*t) ((1-α)*t) := by
  have p : 0 < t := (mul_pos (by norm_num : (0:ℝ) < 3)
    (endFactor_pos h.left)).trans_le ht
  have e := fraction_room h.left p 3 (by norm_num; exact ht)
  rw [add_comm (α*t),Lower.z_eq] at e
  have w : Tilt.Range ((1-α)*t) (α*t) :=
    ⟨d,by linarith [mul_le_mul_of_nonneg_right l p.le],e⟩
  exact (w.admits uniformInterval).swap

lemma near_upper_compact :
    ∀ᶠ α in 𝓝 (1/2 : ℝ), ∀ t ∈ Icc (2*log 4) 7,
      1/2 ≤ α → NearBounds α → upperStart α ≤ t → Feasible (α*t) ((1-α)*t) := by
  refine uniform_segment _ ?_
  intro t _
  by_cases e : t < upperStart (1/2)
  · have c : ContinuousAt upperStart (1/2) :=
      continuousAt_const.mul (endFactor_continuous half_nearBounds.left)
    have m : ContinuousAt (fun z : ℝ × ℝ => upperStart z.1) (1/2,t) := by
      unfold upperStart endFactor
      fun_prop (disch := norm_num)
    have d : ContinuousAt (fun z : ℝ × ℝ => z.2) (1/2,t) := continuousAt_snd
    filter_upwards [d.eventually_lt m e] with z hz
    exact fun _ _ u => (hz.not_ge u).elim
  let f : ℝ × ℝ → ℝ := fun z => (1-z.1)*z.2
  let g : ℝ × ℝ → ℝ := fun z => z.1*z.2
  have cf : ContinuousAt f (1/2,t) := by unfold f; fun_prop
  have cg : ContinuousAt g (1/2,t) := by unfold g; fun_prop
  by_cases small : t ≤ 6
  · rw [half_upperStart] at e
    have d : Tilt.OpenData (f (1/2,t)) (g (1/2,t)) := by
      change Tilt.OpenData ((1-1/2)*t) (1/2*t)
      rw [show (1:ℝ)-1/2 = 1/2 by norm_num]
      exact Tilt.segment ⟨by linarith,by linarith⟩
    filter_upwards [d.near_open cf cg] with z hz
    exact fun l h u => tilt_admits l h u hz
  have s : 3 < f (1/2,t) := by
    change 3 < (1-1/2)*t
    linarith
  have c : ContinuousAt (fun z : ℝ × ℝ => z.1) (1/2,t) := continuousAt_fst
  filter_upwards [continuousAt_const.eventually_lt cf s,
    c.eventually_lt continuousAt_const (by norm_num : (1:ℝ)/2 < 1001/2001)] with z hz hu
  intro l h u
  have p : 0 < z.2 := (mul_pos (by norm_num : (0:ℝ) < 3) (endFactor_pos h.left)).trans_le u
  exact three_from_smaller l hu.le p hz.le

theorem near_upper :
    ∀ᶠ α in 𝓝 (1/2 : ℝ), 1/2 ≤ α →
      ∀ t, upperStart α ≤ t → Feasible (α*t) ((1-α)*t) := by
  have c : ContinuousAt (fun x : ℝ => x) (1/2) := continuousAt_id
  filter_upwards [near_bounds,near_upper_compact,
    c.eventually_lt continuousAt_const (by norm_num : (1:ℝ)/2 < 1001/2001)]
    with α h s hu
  intro l t ht
  by_cases u : t ≤ 7
  · have q := lowerEndpoint_strictMono.monotoneOn half_nearBounds.left h.left l
    rw [half_lowerEndpoint] at q
    exact s t ⟨q.trans (h.order.le.trans ht),u⟩ l h ht
  exact near_three l hu.le (by linarith)

theorem near_eventual :
    ∀ᶠ α in 𝓝 (1/2 : ℝ), 1/2 ≤ α → ∀ u, UpperRoot α u → ∀ t,
      Feasible (α*t) ((1-α)*t) ↔ t ∈ Icc (lowerEndpoint α) u ∪ Ici (upperStart α) := by
  filter_upwards [near_bounds,near_low,near_upper] with α h first second
  intro o u r t
  exact ⟨fun f => f.near h o r,fun e => e.elim (first o u r t) (second o t)⟩

/-- Theorem `thm:near` for deterministic partitions on the unit interval. -/
theorem near_interval :
    ∃ ε : ℝ, 0 < ε ∧ ∀ α : ℝ, 1/2 ≤ α → α < 1/2 + ε →
      ∃ u, UpperRoot α u ∧ lowerEndpoint α < u ∧ u < upperStart α ∧
        (∀ w, UpperRoot α w → w = u) ∧
        ∀ t, Feasible (α*t) ((1-α)*t) ↔
          t ∈ Icc (lowerEndpoint α) u ∪ Ici (upperStart α) := by
  obtain ⟨ε,hε,hp⟩ := Metric.eventually_nhds_iff.mp (near_bounds.and near_eventual)
  refine ⟨ε,hε,fun α hα hu => ?_⟩
  obtain ⟨p,w⟩ := hp (y := α) (by rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hα)]; linarith)
  obtain ⟨r,t,l,g⟩ := p.root
  exact ⟨r,t,l,g,fun _ q => q.unique p.left t,w hα r t⟩

theorem isolated_equal_proportion :
    ∃ ε : ℝ, 0 < ε ∧ ∀ α : ℝ, 1/2 ≤ α → α < 1/2+ε →
      (Feasible (α*(2*log 4)) ((1-α)*(2*log 4)) ↔ α = 1/2) := by
  obtain ⟨ε,hε,hp⟩ := near_interval
  refine ⟨min ε (1/4),lt_min hε (by norm_num),fun α hα hu => ?_⟩
  have lε := min_le_left ε (1/4)
  have uε := min_le_right ε (1/4)
  obtain ⟨r,_,l,g,_,w⟩ := hp α hα (by linarith)
  rw [w]
  constructor
  · intro z
    by_contra bad
    have x := lowerEndpoint_strictMono half_nearBounds.left
      (show α ∈ Ioo (0:ℝ) 1 from ⟨by linarith, by linarith⟩)
      (lt_of_le_of_ne hα (Ne.symm bad))
    rw [half_lowerEndpoint] at x
    rcases z with z|z
    · exact x.not_ge z.1
    · exact (x.trans (l.trans g)).not_ge z
  · rintro rfl
    exact Or.inl ⟨half_lowerEndpoint.le,half_lowerEndpoint.ge.trans l.le⟩

end FinitePoissonSplitting
