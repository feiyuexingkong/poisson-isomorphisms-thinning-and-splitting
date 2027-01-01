module

public import EqualBoundary

@[expose] public section

/-! # Necessary interval bounds for independent perturbations of the rates -/
open Set Filter MeasureTheory Real
open scoped Topology
noncomputable section
namespace FinitePoissonSplitting

def endFactor (x : ℝ) := -log x / (1-x)

def lowerEndpoint (α : ℝ) := 2 * endFactor (1-α)

def upperStart (α : ℝ) := 3 * endFactor α

def capacityDiff (α u : ℝ) := exp (α*u) + exp ((1-α)*u) - (2+u+u^2/2)

variable {α u v : ℝ}

theorem flip_unit (ha : α ∈ Ioo (0:ℝ) 1) : 1-α ∈ Ioo (0:ℝ) 1 :=
  ⟨sub_pos.mpr ha.2, sub_lt_self _ ha.1⟩

theorem endFactor_pos (ha : α ∈ Ioo (0:ℝ) 1) : 0 < endFactor α :=
  div_pos (neg_pos.mpr (log_neg ha.1 ha.2)) (sub_pos.mpr ha.2)

theorem endFactor_strictAnti : StrictAntiOn endFactor (Ioo (0:ℝ) 1) := by
  intro x hx y hy hxy
  have h := strictConcaveOn_log_Ioi.secant_strict_mono
    (a := 1) (x := x) (y := y) zero_lt_one hx.1 hy.1 hx.2.ne hy.2.ne hxy
  rw [log_one, sub_zero, sub_zero, ← neg_sub 1 y, ← neg_sub 1 x, div_neg, div_neg] at h
  simpa only [endFactor, neg_div] using h

theorem cutoff_fraction (ha : α ∈ Ioo (0:ℝ) 1) (hu : 0 < u) (k : ℕ) :
    cutoff (α*u) ((1-α)*u) < k ↔ u < k * endFactor α := by
  have pa := ha.1
  have pb := (flip_unit ha).1
  have l := neg_pos.mpr (log_neg pa ha.2)
  have e : 1 + ((1-α)*u)/(α*u) = α⁻¹ := by field_simp; ring
  rw [cutoff, e, log_inv, Nat.floor_lt (div_pos (mul_pos pb hu) l).le,
    div_lt_iff₀ l, endFactor, ← mul_div_assoc, lt_div_iff₀ pb, mul_comm (1-α)]

theorem lowerEndpoint_eq (α : ℝ) : lowerEndpoint α = -2 * log (1-α) / α := by
  rw [lowerEndpoint, endFactor, sub_sub_cancel]
  ring

theorem upperStart_eq (α : ℝ) : upperStart α = -3 * log α / (1-α) := by
  rw [upperStart, endFactor]
  ring

theorem lowerEndpoint_strictMono : StrictMonoOn lowerEndpoint (Ioo (0:ℝ) 1) := by
  intro x hx y hy hxy
  exact mul_lt_mul_of_pos_left (endFactor_strictAnti (flip_unit hy)
    (flip_unit hx) (sub_lt_sub_left hxy _)) (by norm_num)

theorem capacityDiff_scaled (ha : α ∈ Ioo (0:ℝ) 1) (hu : 0 < u) :
    capacityDiff α u / u^2 = α^2 * squareRemainder (α*u) +
      (1-α)^2 * squareRemainder ((1-α)*u) - 1/2 := by
  have p := ha.1
  have q := (flip_unit ha).1
  rw [capacityDiff, squareRemainder, squareRemainder]
  field_simp
  ring

theorem capacityDiff_increasing (ha : α ∈ Ioo (0:ℝ) 1) :
    StrictMonoOn (fun u => capacityDiff α u / u^2) (Ioi 0) := by
  intro x hx y hy hxy
  have p := ha.1
  have q := (flip_unit ha).1
  have a := squareRemainder_mono (mul_pos p hx) (mul_pos p hy)
    (mul_lt_mul_of_pos_left hxy p)
  have b := squareRemainder_mono (mul_pos q hx) (mul_pos q hy)
    (mul_lt_mul_of_pos_left hxy q)
  change capacityDiff α x / x^2 < capacityDiff α y / y^2
  rw [capacityDiff_scaled ha hx, capacityDiff_scaled ha hy]
  linarith [mul_lt_mul_of_pos_left a (sq_pos_of_pos p),
    mul_lt_mul_of_pos_left b (sq_pos_of_pos q)]

structure UpperRoot (α u : ℝ) : Prop where
  pos : 0 < u
  eqn : exp (α*u) + exp ((1-α)*u) = 2 + u + u^2/2

theorem UpperRoot.normal (h : UpperRoot α u) : capacityDiff α u / u^2 = 0 := by
  rw [capacityDiff, h.eqn, sub_self, zero_div]

theorem UpperRoot.unique (h : UpperRoot α u) (ha : α ∈ Ioo (0:ℝ) 1)
    (g : UpperRoot α v) : u = v :=
  (capacityDiff_increasing ha).injOn h.pos g.pos (h.normal.trans g.normal.symm)

theorem UpperRoot.test (h : UpperRoot α u) (ha : α ∈ Ioo (0:ℝ) 1)
    (hv : 0 < v) : capacityDiff α v ≤ 0 ↔ v ≤ u := by
  rw [← (capacityDiff_increasing ha).le_iff_le hv h.pos, h.normal,
    div_le_iff₀ (by positivity), zero_mul]

theorem half_endFactor : endFactor (1/2) = log 4 := by
  rw [endFactor, one_div, log_inv, log_four_eq]
  ring

theorem half_lowerEndpoint : lowerEndpoint (1/2) = 2 * log 4 := by
  rw [lowerEndpoint, show (1:ℝ)-1/2 = 1/2 by norm_num, half_endFactor]

theorem half_upperStart : upperStart (1/2) = 2 * log 8 := by
  rw [upperStart, half_endFactor, log_four_eq, log_eight_eq]
  ring

theorem half_capacityDiff (x : ℝ) :
    capacityDiff (1/2) (2*x) = 2 * (exp x - (1+x+x^2)) := by
  rw [capacityDiff, show (1:ℝ)-1/2 = 1/2 by norm_num, show 1/2*(2*x) = x by ring]
  ring

theorem half_UpperRoot (p : DiagonalRoot u) : UpperRoot (1/2) (2*u) := by
  refine ⟨mul_pos (by norm_num) p.pos, sub_eq_zero.mp ?_⟩
  change capacityDiff (1/2) (2*u) = 0
  rw [half_capacityDiff, p.eqn, sub_self, mul_zero]

structure NearBounds (α : ℝ) : Prop where
  left : α ∈ Ioo (0:ℝ) 1
  order : lowerEndpoint α < upperStart α
  demand : 1 + lowerEndpoint α < exp ((1-α) * (2 * endFactor α))
  lower : capacityDiff α (lowerEndpoint α) < 0
  upper : 0 < capacityDiff α (upperStart α)

theorem half_nearBounds : NearBounds (1/2) where
  left := ⟨by norm_num, by norm_num⟩
  order := by
    rw [half_lowerEndpoint, half_upperStart]
    exact mul_lt_mul_of_pos_left (log_lt_log (by norm_num) (by norm_num)) (by norm_num)
  demand := by
    rw [half_lowerEndpoint, half_endFactor, show (1-1/2)*(2*log 4) = log 4 by ring,
      exp_log (by norm_num), log_four_eq]
    linarith [log_two_bracket.2]
  lower := by rw [half_lowerEndpoint, half_capacityDiff]; linarith [below_log_four]
  upper := by rw [half_upperStart, half_capacityDiff]; linarith [above_log_eight]

theorem endFactor_continuous {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    ContinuousAt endFactor x :=
  (continuousAt_log hx.1.ne').neg.div (continuousAt_const.sub continuousAt_id)
    (sub_ne_zero.mpr hx.2.ne')

theorem capacityDiff_continuous {f : ℝ → ℝ} (hf : ContinuousAt f α) :
    ContinuousAt (fun x => capacityDiff x (f x)) α :=
  ((continuous_exp.continuousAt.comp (continuousAt_id.mul hf)).add
    (continuous_exp.continuousAt.comp ((continuousAt_const.sub continuousAt_id).mul hf))).sub
      ((continuousAt_const.add hf).add ((hf.pow 2).div_const 2))

theorem near_bounds : ∀ᶠ α in 𝓝 (1/2 : ℝ), NearBounds α := by
  have p := half_nearBounds
  have a := endFactor_continuous p.left
  have b := (endFactor_continuous (flip_unit p.left)).comp (x := 1/2)
    (continuousAt_const.sub continuousAt_id)
  have l : ContinuousAt lowerEndpoint (1/2) := continuousAt_const.mul b
  have t : ContinuousAt upperStart (1/2) := continuousAt_const.mul a
  have d : ContinuousAt (fun x => exp ((1-x)*(2*endFactor x))) (1/2) :=
    continuous_exp.continuousAt.comp
      ((continuousAt_const.sub continuousAt_id).mul (continuousAt_const.mul a))
  filter_upwards [Ioo_mem_nhds p.left.1 p.left.2, l.eventually_lt t p.order,
      (continuousAt_const.add l).eventually_lt d p.demand,
      (capacityDiff_continuous l).eventually_lt continuousAt_const p.lower,
      continuousAt_const.eventually_lt (capacityDiff_continuous t) p.upper] with x hx h1 h2 h3 h4
  exact ⟨hx, h1, h2, h3, h4⟩

theorem NearBounds.root (h : NearBounds α) :
    ∃ u, UpperRoot α u ∧ lowerEndpoint α < u ∧ u < upperStart α := by
  have m : 0 < lowerEndpoint α :=
    mul_pos (by norm_num) (endFactor_pos (flip_unit h.left))
  have c : Continuous (capacityDiff α) :=
    ((continuous_exp.comp (continuous_const.mul continuous_id)).add
      (continuous_exp.comp (continuous_const.mul continuous_id))).sub
      ((continuous_const.add continuous_id).add ((continuous_id.pow 2).div_const 2))
  obtain ⟨r, hr, e⟩ := intermediate_value_Icc h.order.le c.continuousOn ⟨h.lower.le, h.upper.le⟩
  refine ⟨r, ⟨m.trans_le hr.1, sub_eq_zero.mp e⟩, lt_of_le_of_ne hr.1 ?_, lt_of_le_of_ne hr.2 ?_⟩
  · rintro rfl
    exact h.lower.ne e
  · rintro rfl
    exact h.upper.ne' e

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {ν : ℕ → Measure X} [∀ i, IsProbabilityMeasure (ν i)]
  {N : X → ℕ} {A B : X → X}

theorem Split.near_necessary (h : Split μ ν N A B (α*v) ((1-α)*v))
    (hp : NearBounds α) (ho : 1/2 ≤ α) (hu : UpperRoot α u) :
    v ∈ Icc (lowerEndpoint α) u ∪ Ici (upperStart α) := by
  have pa := hp.left
  have pb := flip_unit pa
  have hv : 0 < v := pos_of_mul_pos_right h.ma pa.1.le
  have hb : endFactor α ≤ endFactor (1-α) := endFactor_strictAnti.antitoneOn pb pa (by linarith)
  have ca := cutoff_fraction pa hv
  have cb := cutoff_fraction pb hv
  rw [sub_sub_cancel] at cb
  have e : α*v + (1-α)*v = v := by ring
  have h2 : 2 * endFactor α ≤ v := by
    by_contra! bad
    have ka := (ca 2).mpr (by norm_num; exact bad)
    have kb := (cb 2).mpr (by norm_num; linarith)
    exact h.pair_cutoff.elim ka.not_ge kb.not_ge
  have low : lowerEndpoint α ≤ v := by
    by_contra! bad
    have kb := (cb 2).mpr (by norm_num; exact bad)
    have t := h.swap.side_capacity kb
    rw [add_comm ((1-α)*v), e] at t
    norm_num [Finset.sum_range_succ] at t
    have l := exp_le_exp.mpr (mul_le_mul_of_nonneg_left h2 pb.1.le)
    linarith [hp.demand]
  by_cases h3 : v < upperStart α
  · have ka := (ca 3).mpr (by norm_num; exact h3)
    have kb := (cb 3).mpr (by norm_num; unfold upperStart at h3; linarith)
    have bound := h.third_capacity ka kb
    rw [e] at bound
    exact Or.inl ⟨low, (hu.test pa hv).mp (sub_nonpos.mpr bound)⟩
  · exact Or.inr (le_of_not_gt h3)

theorem Split.unequal_at_first_excluded (h : Split μ ν N A B (α * (2 * log 4))
    ((1-α) * (2 * log 4))) (hα : 1/2 < α) (hp : NearBounds α) : False := by
  obtain ⟨u,hu,_,_⟩ := hp.root
  have bad : 2*log 4 < lowerEndpoint α := by
    rw [← half_lowerEndpoint]
    exact lowerEndpoint_strictMono half_nearBounds.left hp.left hα
  rcases h.near_necessary hp hα.le hu with v | v
  · exact bad.not_ge v.1
  · exact (bad.trans hp.order).not_ge v

theorem near_interval_necessary :
    ∃ ε : ℝ, 0 < ε ∧ ∀ α : ℝ, 1/2 ≤ α → α < 1/2 + ε →
      ∃ u, UpperRoot α u ∧ lowerEndpoint α < u ∧ u < upperStart α ∧
        (∀ w, UpperRoot α w → w = u) ∧
        ∀ {μ : Measure X} [IsProbabilityMeasure μ] {ν : ℕ → Measure X}
          [∀ i, IsProbabilityMeasure (ν i)] {N : X → ℕ} {A B : X → X} {v : ℝ},
          Split μ ν N A B (α*v) ((1-α)*v) →
            v ∈ Icc (lowerEndpoint α) u ∪ Ici (upperStart α) := by
  obtain ⟨ε, hε, hp⟩ := Metric.eventually_nhds_iff.mp near_bounds
  refine ⟨ε, hε, fun α hα hu => ?_⟩
  have p : NearBounds α := hp (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hα)]; linarith)
  obtain ⟨u, r, l, t⟩ := p.root
  refine ⟨u, r, l, t, fun _ g => g.unique p.left r, ?_⟩
  intro μ _ ν _ N A B v h
  exact h.near_necessary p hα r

end FinitePoissonSplitting
