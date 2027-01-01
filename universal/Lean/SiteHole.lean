module

public import SiteGrid

@[expose] public section

/-!
# Exponential retained-site hole bound in every positive dimension

At scale 100 d m + 1 a hole forces all m^d independent tests to fail.
The same constants work at every retention probability in [0,1].
-/
open Set Function Metric MeasureTheory Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Clusters
open Config Sites

variable {d : ℕ} [NeZero d] {r : ℝ≥0} {μ : Measure (Process d)}

def hole (o : Space d) (R q : ℝ) : Set (Data (Space d) × (ℕ → ℝ)) :=
  {w | ∀ i : ℕ, dist (numbered 0 w.1.1 i) o < R → q ≤ w.2 i}

omit [NeZero d] in
theorem hole_meas (o : Space d) (R q : ℝ) : MeasurableSet (hole o R q) := by
  unfold hole
  rw [ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  have m : Measurable (fun w : Data (Space d) × (ℕ → ℝ) => numbered 0 w.1.1 i) :=
    (numbered_meas 0).comp (measurable_fst.fst.prodMk measurable_const)
  exact (measurableSet_lt (m.dist measurable_const) measurable_const).imp
    (measurableSet_le measurable_const ((measurable_pi_apply i).comp measurable_snd))

theorem hole_power (P : Poisson volume r μ) (hr : 0 < r)
    (m : ℕ) (o : Space d) {q : ℝ} (hq : q ≤ 1) :
    law μ (hole o (100 * d * m + 1) q) ≤
      (1 - ENNReal.ofReal q * μ (hit 0)) ^ (m^d) := by
  obtain ⟨p,sep,b⟩ := grid_packing d m o
  rw [← retained_avoid P hr sep _ hq]
  apply measure_mono
  intro w hw j i h
  apply hw i
  linarith [dist_triangle (numbered 0 w.1.1 i) (p j) o,b j j.isLt]

theorem hole_exp (P : Poisson volume r μ) (hr : 0 < r) (m : ℕ) (o : Space d)
    {q : ℝ} (lq : 0 ≤ q) (hq : q ≤ 1) :
    law μ (hole o (100 * d * m + 1) q) ≤
      ENNReal.ofReal (Real.exp (-(q * μ.real (hit 0)) * (m:ℝ)^d)) := by
  have := P.prob
  have h : 1 - ENNReal.ofReal q * μ (hit 0) =
      ENNReal.ofReal (1 - q * μ.real (hit 0)) := by
    rw [ENNReal.ofReal_sub _ (mul_nonneg lq measureReal_nonneg),ENNReal.ofReal_one,
      ENNReal.ofReal_mul lq,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have g : 1 - q * μ.real (hit 0) ≤ Real.exp (-(q * μ.real (hit 0))) := by
    linarith [Real.add_one_le_exp (-(q * μ.real (hit 0)))]
  apply le_trans (hole_power P hr m o hq)
  rw [h,mul_comm (-(q * μ.real (hit 0))),← Nat.cast_pow,Real.exp_natCast_mul,
    ENNReal.ofReal_pow (Real.exp_pos _).le]
  exact pow_le_pow_left₀ (by positivity) (ENNReal.ofReal_le_ofReal g) _


theorem holes (P : Poisson volume r μ) (hr : 0 < r) :
    ∃ c : ℝ, 0 < c ∧ ∀ (o : Space d) (R q : ℝ), 400 * d ≤ R → 0 ≤ q → q ≤ 1 →
      law μ (hole o R q) ≤ ENNReal.ofReal (Real.exp (-c * q * R^d)) := by
  have := P.prob
  have h : 0 < μ.real (hit 0) := ENNReal.toReal_pos (hit_positive P hr 0).ne' (measure_ne_top _ _)
  have hd : (1:ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have hd' : (0:ℝ) < d := by linarith
  refine ⟨μ.real (hit 0) / (400 * d)^d,by positivity,?_⟩
  intro o R q l hq uq
  have hR : 0 ≤ R := by linarith
  let m := ⌊R / (200 * d)⌋₊
  have a : (m:ℝ) * (200 * d) ≤ R := (le_div_iff₀ (by positivity)).mp
    (Nat.floor_le (by positivity : 0 ≤ R / (200 * d)))
  have b : R < ((m:ℝ) + 1) * (200 * d) :=
    (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)
  have i : 100 * (d:ℝ) * m + 1 ≤ R := by linarith
  have j : R / (400 * d) ≤ m := by rw [div_le_iff₀ (by positivity)]; linarith
  refine (measure_mono (show hole o R q ⊆ hole o (100 * (d:ℝ) * m + 1) q from
    fun _ ht k e => ht k (e.trans_le i))).trans ((hole_exp P hr m o hq uq).trans ?_)
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ -(q * μ.real (hit 0)) * (R / (400 * d)) ^ d :=
      mul_le_mul_of_nonpos_left (pow_le_pow_left₀ (by positivity) j _) (by
        exact neg_nonpos.mpr (mul_nonneg hq h.le))
    _ = _ := by rw [div_pow]; ring

end UniversalPoisson.Clusters
