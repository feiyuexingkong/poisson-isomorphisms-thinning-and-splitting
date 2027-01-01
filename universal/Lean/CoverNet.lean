module

public import SiteHole

@[expose] public section

/-! # Simultaneous local covering by retained sites -/
open Set Function Metric MeasureTheory Filter Bornology
open scoped NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Levels
open Config Sites Clusters

variable {d : ℕ} {r : ℝ≥0} {μ : Measure (Process d)}

abbrev State (d : ℕ) := Data (Space d) × (ℕ → ℝ)

def pt (w : State d) (i : ℕ) : Space d := numbered 0 w.1.1 i

theorem pt_meas : Measurable (uncurry (pt (d := d))) :=
  (numbered_meas 0).comp (measurable_fst.fst.fst.prodMk measurable_snd)

def Covers (w : State d) (q R a : ℝ) : Prop :=
  ∀ z : Space d, dist z 0 ≤ R → ∃ i, w.2 i < q ∧ dist z (pt w i) < a

theorem net_exists (d : ℕ) :
    ∃ t : Finset (Space d), ∀ (R : ℝ), 0 < R → ∀ z : Space d, dist z 0 ≤ R →
      ∃ y ∈ t, dist z (R • y) < R/100 := by
  obtain ⟨t,ht⟩ := (isCompact_closedBall (0 : Space d) 1).elim_finite_subcover
    (fun z => ball z (1/100)) (fun _ => isOpen_ball)
    (fun x _ => mem_iUnion.mpr ⟨x,mem_ball_self (by norm_num)⟩)
  refine ⟨t,fun R hR z hz => ?_⟩
  have m : R⁻¹ • z ∈ closedBall (0 : Space d) 1 := by
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR),
      inv_mul_le_iff₀ hR,mul_one,← dist_zero_right]
    exact hz
  obtain ⟨y,hy⟩ := mem_iUnion.mp (ht m)
  obtain ⟨h,b⟩ := mem_iUnion.mp hy
  have l := mul_lt_mul_of_pos_left (mem_ball.mp b) hR
  have e := dist_smul₀ R (R⁻¹ • z) y
  rw [smul_inv_smul₀ hR.ne',Real.norm_eq_abs,abs_of_pos hR] at e
  exact ⟨y,h,by linarith⟩

def Mesh (t : Finset (Space d)) : Prop :=
  ∀ R : ℝ, 0 < R → ∀ z : Space d, dist z 0 ≤ R → ∃ y ∈ t, dist z (R • y) < R/100

def failed (t : Finset (Space d)) (q a : ℝ) : Set (State d) :=
  ⋃ y ∈ t, hole ((100*a) • y) a q

theorem failed_meas (t : Finset (Space d)) (q a : ℝ) : MeasurableSet (failed t q a) :=
  MeasurableSet.biUnion t.countable_toSet fun _ _ => hole_meas _ _ _

theorem covers {t : Finset (Space d)} (h : Mesh t) {w : State d}
    {q a : ℝ} (ha : 0 < a) (m : w ∉ failed t q a) : Covers w q (100*a) (2*a) := by
  intro z hz
  obtain ⟨y,hy,l⟩ := h _ (by positivity) z hz
  by_contra bad
  apply m
  refine mem_iUnion.mpr ⟨y,mem_iUnion.mpr ⟨hy,?_⟩⟩
  intro i hi
  exact le_of_not_gt (fun lt => bad ⟨i,lt,by
    change dist (pt w i) ((100*a) • y) < a at hi
    linarith [dist_triangle z ((100*a) • y) (pt w i),dist_comm (pt w i) ((100*a) • y)]⟩)

variable [NeZero d]

theorem failed_power (P : Poisson volume r μ) (hr : 0 < r)
    (t : Finset (Space d)) {q : ℝ} (hq : q ≤ 1) (m : ℕ) :
    law μ (failed t q (100*d*m+1)) ≤ t.card *
      (1 - ENNReal.ofReal q * μ (hit 0)) ^ (m^d) := by
  refine (measure_biUnion_finset_le _ _).trans ?_
  simpa only [Finset.sum_const,nsmul_eq_mul] using
    Finset.sum_le_sum (s := t) (fun y _ => hole_power P hr m (((100:ℝ)*(100*d*m+1)) • y) hq)

theorem cover_large (P : Poisson volume r μ) (hr : 0 < r)
    {q : ℝ} (lq : 0 < q) (hq : q ≤ 1) :
    ∀ᵐ w ∂law μ, ∀ N : ℕ, ∃ a : ℝ, (N:ℝ) < a ∧ Covers w q (100*a) (2*a) := by
  obtain ⟨t,ht⟩ := net_exists d
  have h : 1 - ENNReal.ofReal q * μ (hit 0) < 1 :=
    ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero
      (mul_ne_zero (ENNReal.ofReal_pos.mpr lq).ne' (hit_positive P hr _).ne')
  have p : Tendsto (fun m : ℕ => m^d) atTop atTop :=
    tendsto_atTop_mono (Nat.le_self_pow (NeZero.ne d)) tendsto_id
  have b := ENNReal.Tendsto.const_mul (a := (t.card:ℝ≥0∞))
    ((ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one h).comp p) (Or.inr (by finiteness))
  rw [mul_zero] at b
  apply ae_all_iff.mpr
  intro N
  apply ae_iff.mpr
  apply nonpos_iff_eq_zero.mp
  apply ge_of_tendsto b
  filter_upwards [eventually_ge_atTop N] with m hm
  refine (measure_mono ?_).trans (failed_power P hr t hq m)
  intro w bad
  by_contra no
  have hd : (1:ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have hm' : (N:ℝ) ≤ m := by exact_mod_cast hm
  exact bad ⟨100*d*m+1,by nlinarith, covers ht (by positivity) no⟩

end UniversalPoisson.Levels
