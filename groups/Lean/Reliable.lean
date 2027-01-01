module

public import GeodesicVolume
public import VolumeTail
public import SeedNest

@[expose] public section

/-!
# Measurable local tests with a stretched volume bound
-/

open MeasureTheory MeasurableSpace Set Filter Function TopologicalSpace Metric Bornology
open UniversalPoisson UniversalPoisson.Config FinitePoissonSplitting
open scoped ENNReal NNReal

noncomputable section
namespace Homogeneous
open IIDCloud
variable {E : Type*} [MetricSpace E] [MeasurableSpace E] {η : Measure E}
variable {S : Scene η} {T U : Type*} [MeasurableSpace T] [MeasurableSpace U]
  {μ : Measure T} {ν : Measure U}


structure Reliable (S : Scene η) (μ : Measure T) (C : ℕ → Set T) : Prop where
  meas : ∀ n, MeasurableSet (C n)
  bound : ∃ c : ℝ, 0 < c ∧ ∃ M : ℝ, 0 < M ∧ ∃ d : ℝ, ∀ n : ℕ, d ≤ (n:ℝ) →
    μ.real (C n)ᶜ ≤ M * Real.exp (-c * S.vol (n/6))

def Certified (S : Scene η) (μ : Measure T) (P : T → ℝ → ℝ → Prop) :=
  (∀ᵐ x ∂μ, ∀ s : ℝ, ∃ R : ℝ, P x s R) ∧
    ∃ R : T → ℝ, VolumeTail S μ R ∧ ∀ᵐ x ∂μ, P x 1 (R x)

namespace Reliable
variable {C D : ℕ → Set T} (h : Reliable S μ C)
include h

theorem preimage {f : U → T} (m : MeasurePreserving f ν μ) :
    Reliable S ν (fun i => f ⁻¹' C i) := by
  obtain ⟨c,hc,M,hM,d,b⟩ := h.bound
  refine ⟨fun n => (h.meas n).preimage m.measurable,c,hc,M,hM,d,?_⟩
  intro n hn
  rw [← preimage_compl,m.measureReal_preimage (h.meas n).compl.nullMeasurableSet]
  exact b _ hn

theorem inter [IsProbabilityMeasure μ] (h' : Reliable S μ D) :
    Reliable S μ (fun i => C i ∩ D i) := by
  obtain ⟨c,hc,M,hM,d,b⟩ := h.bound
  obtain ⟨a,ha,N,hN,e,k⟩ := h'.bound
  refine ⟨fun n => (h.meas n).inter (h'.meas n),min c a,lt_min hc ha,
    M+N,add_pos hM hN,max d e,?_⟩
  intro n hn
  rw [compl_inter,add_mul]
  have l := max_le_iff.mp hn
  apply (measureReal_union_le _ _).trans
  have fall {i j : ℝ} (h : i ≤ j) :
      Real.exp (-j*S.vol (n/6)) ≤ Real.exp (-i*S.vol (n/6)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h) (S.vol_nonneg _))
  exact add_le_add
    ((b n l.1).trans (mul_le_mul_of_nonneg_left (fall (min_le_left _ _)) hM.le))
    ((k n l.2).trans (mul_le_mul_of_nonneg_left (fall (min_le_right _ _)) hN.le))

variable [BorelSpace E] [ProperSpace E] [NoncompactSpace E]
  [IsFiniteMeasureOnCompacts η] [η.IsOpenPosMeasure] [IsProbabilityMeasure μ]

lemma eventually_pass : ∀ᵐ x ∂μ, ∀ s : ℝ, ∃ n : ℕ, s ≤ (n:ℝ) ∧ x ∈ C n := by
  obtain ⟨c,hc,M,hM,d,b⟩ := h.bound
  have passes (k : ℕ) : ∀ᵐ x ∂μ, ∃ n : ℕ, k ≤ n ∧ x ∈ C n := by
    let B := {x | ¬ ∃ n : ℕ, k ≤ n ∧ x ∈ C n}
    rw [ae_iff]
    change μ B = 0
    by_contra ne
    have e : 0 < μ.real B := ENNReal.toReal_pos ne (measure_ne_top _ _)
    obtain ⟨r,hr⟩ := S.vol_unbounded (M / μ.real B / c)
    obtain ⟨n,hn⟩ := exists_nat_gt (max d (max (k:ℝ) (6*r)))
    have a : k ≤ n := by
      have u : (k:ℝ) ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn.le)
      exact_mod_cast u
    have sub : B ⊆ (C n)ᶜ := fun _ z y => z ⟨n,a,y⟩
    have u := (measureReal_mono sub).trans (b n (le_max_left _ _ |>.trans hn.le))
    have w := S.vol_mono (show r ≤ n/6 by
      linarith [le_max_right (k:ℝ) (6*r),le_max_right d (max (k:ℝ) (6*r))])
    have small : M / μ.real B < Real.exp (c*S.vol (n/6)) := by
      refine lt_of_lt_of_le ?_ (Real.add_one_le_exp _)
      linarith [(div_lt_iff₀ hc).mp hr,mul_le_mul_of_nonneg_left w hc.le]
    rw [neg_mul,Real.exp_neg,← div_eq_mul_inv] at u
    have t := (div_lt_iff₀ e).mp small
    linarith [(le_div_iff₀ (Real.exp_pos _)).mp u]
  filter_upwards [ae_all_iff.mpr passes] with x hx s
  obtain ⟨k,hk⟩ := exists_nat_ge s
  obtain ⟨n,a,z⟩ := hx k
  exact ⟨n,hk.trans (by exact_mod_cast a),z⟩


open PoissonGroups.Binary (seek seek_meas seek_le request)

theorem certify {P : T → ℝ → ℝ → Prop}
    (step : ∀ n : ℕ, ∀ x ∈ C n, ∀ s : ℝ, s ≤ n → P x s (9*n)) :
    Certified S μ P := by
  let k := fun x => seek (fun n => (1:ℝ) ≤ n ∧ x ∈ C n)
  let R := fun x => 9*(k x:ℝ)
  refine ⟨?_,R,?_,?_⟩
  · filter_upwards [h.eventually_pass] with x hx s
    obtain ⟨n,a,y⟩ := hx s
    exact ⟨_,step n x y s a⟩
  · have mk : Measurable k := by
      refine seek_meas ?_
      intro n
      exact (MeasurableSet.const _).inter (h.meas n)
    obtain ⟨c,hc,M,hM,d,b⟩ := h.bound
    refine tail_of_large (measurable_const.mul ((measurable_of_countable (fun i : ℕ => (i:ℝ))).comp mk))
      (fun _ => by unfold R; positivity) hc
      (show (0:ℝ) < 1/108 by norm_num) hM (max 18 (18*d)) ?_
    intro u hu
    have m := max_le_iff.mp hu
    let n := ⌊u/9⌋₊
    have lo : u/9 < (n:ℝ)+1 := Nat.lt_floor_add_one _
    have hi : (n:ℝ) ≤ u/9 := Nat.floor_le (by linarith [m.1])
    have sub : {x | u < R x} ⊆ (C n)ᶜ := by
      intro x hx hn
      have e : k x ≤ n := seek_le (p := fun n => (1:ℝ) ≤ n ∧ x ∈ C n)
        ⟨by linarith [m.1],hn⟩
      have z : (k x:ℝ) ≤ n := by exact_mod_cast e
      change u < 9*(k x:ℝ) at hx
      linarith
    have t := S.vol_mono (show (1:ℝ)/108*u ≤ n/6 by linarith [m.1])
    exact ((measureReal_mono sub).trans (b n (by linarith [m.1,m.2]))).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
        linarith [mul_le_mul_of_nonneg_left t hc.le])) hM.le)
  filter_upwards [h.eventually_pass] with x hx
  have t : (1:ℝ) ≤ k x ∧ x ∈ C (k x) :=
    request (p := fun n => (1:ℝ) ≤ n ∧ x ∈ C n) (hx 1)
  exact step _ x t.2 1 t.1

end Reliable
end Homogeneous
