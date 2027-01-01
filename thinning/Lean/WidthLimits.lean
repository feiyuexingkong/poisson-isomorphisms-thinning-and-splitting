module

public import ThirdPoisson

@[expose] public section

/-!
# Convergence of the normalized resource counts and the two covering widths
-/
open MeasureTheory Set Filter IIDCloud
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Tori.Circles
open Counts TV Bands

variable {m k : ℕ} {a b : ℝ}

open Real Large
open scoped Topology

variable {N : ℕ → ℕ} {A : ℕ → ℝ} {x : ℝ}

lemma eventual_regime (hm : Tendsto N atTop atTop)
    (ha : Tendsto A atTop (𝓝[>] 0)) : ∀ᶠ i in atTop, Regime (N i) (A i) := by
  filter_upwards [hm.eventually (eventually_ge_atTop 48),
      ha.eventually (right_small (by norm_num : (0:ℝ) < 1/16))] with i h u
  exact ⟨h,u.1,u.2.le⟩

lemma inverse_limit (hm : Tendsto N atTop atTop) :
    Tendsto (fun i => (N i:ℝ)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hm)

lemma left_limit (hm : Tendsto N atTop atTop) (ha : Tendsto A atTop (𝓝[>] 0)) :
    Tendsto (fun i => leftFactor (N i) (A i)) atTop (𝓝 1) := by
  have p : Tendsto A atTop (𝓝 0) := ha.mono_right nhdsWithin_le_nhds
  simpa only [leftFactor,sub_zero,mul_one] using ((tendsto_const_nhds (x := (1:ℝ))).sub
    (inverse_limit hm)).mul ((tendsto_const_nhds (x := (1:ℝ))).sub p)

lemma right_limit (hm : Tendsto N atTop atTop) (ha : Tendsto A atTop (𝓝[>] 0)) :
    Tendsto (fun i => rightFactor (N i) (A i)) atTop (𝓝 1) := by
  have p : Tendsto A atTop (𝓝 0) := ha.mono_right nhdsWithin_le_nhds
  have y := (tendsto_const_nhds (x := (1:ℝ))).add p
  have t := tendsto_const_nhds (f := (atTop : Filter ℕ)) (x := (2:ℝ))
  have v := (y.add (t.mul (inverse_limit hm))).mul y
  have d := (tendsto_const_nhds (x := (1:ℝ))).sub (t.mul p)
  simpa only [rightFactor,mul_zero,add_zero,mul_one,sub_zero,div_one,Pi.div_def] using!
    v.div d (by norm_num)

lemma slots_limit (hm : Tendsto N atTop atTop) (ha : Tendsto A atTop (𝓝[>] 0)) :
    Tendsto (fun i => slotRatio (N i) (A i)) atTop (𝓝 (1/6)) := by
  have p : Tendsto A atTop (𝓝 0) := ha.mono_right nhdsWithin_le_nhds
  have l : Tendsto (fun i => 1/6 - A i - 2*(N i:ℝ)⁻¹) atTop (𝓝 (1/6)) := by
    simpa only [mul_zero,sub_zero] using ((tendsto_const_nhds (x := (1/6:ℝ))).sub p).sub
      ((tendsto_const_nhds (x := (2:ℝ))).mul (inverse_limit hm))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' l tendsto_const_nhds
    ((eventual_regime hm ha).mono (fun _ e => e.slot_bounds.1))
    ((eventual_regime hm ha).mono (fun _ e => e.slot_bounds.2))

lemma tail_limit (ha : Tendsto A atTop (𝓝[>] 0)) :
    Tendsto (fun i => tailRatio (A i)) atTop (𝓝 (1/6)) := by
  have p : Tendsto A atTop (𝓝 0) := ha.mono_right nhdsWithin_le_nhds
  have v : Tendsto (fun i => exp (A i)) atTop (𝓝 (exp 0)) :=
    Real.continuous_exp.continuousAt.tendsto.comp p
  rw [Real.exp_zero] at v
  have h : ∀ᶠ i in atTop, 0 < A i := ha.eventually self_mem_nhdsWithin
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (v.div_const 6)
    (h.mono (fun _ z => (tail_bounds z).1)) (h.mono (fun _ z => (tail_bounds z).2))

lemma inner_limit (hm : Tendsto N atTop atTop) (ha : Tendsto A atTop (𝓝[>] 0))
    (hx : Tendsto (fun i => N i * A i) atTop (𝓝 x)) :
    Tendsto (fun i => innerWidth (N i) (A i)) atTop (𝓝 (1/2 + x/6)) := by
  rw [← mul_one_div x]
  exact (tendsto_const_nhds.add (hx.mul (slots_limit hm ha))).congr'
    ((eventual_regime hm ha).mono fun _ r => r.inner_formula.symm)

lemma outer_limit (hm : Tendsto N atTop atTop) (ha : Tendsto A atTop (𝓝[>] 0))
    (hx : Tendsto (fun i => N i * A i) atTop (𝓝 x)) :
    Tendsto (fun i => outerWidth (N i) (A i)) atTop (𝓝 (1/2 + x/6)) := by
  rw [← mul_one_div x]
  exact (tendsto_const_nhds.add (hx.mul (tail_limit ha))).congr'
    ((eventual_regime hm ha).mono fun _ r => r.outer_formula.symm)

end Tori.Circles
end EquivariantThinning
