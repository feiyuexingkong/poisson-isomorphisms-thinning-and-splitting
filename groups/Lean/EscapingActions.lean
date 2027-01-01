module

public import PushConfig
public import MixingGeneral

@[expose] public section

/-!
# Poisson zero-one law for an escaping sequence

A sequence sending almost every point eventually outside each bounded
window gives asymptotic independence of avoidance events. The generating
π-system argument extends this to all measurable tests. Invariance under
the individual maps is sufficient for the zero-one conclusion.
-/

open MeasureTheory MeasurableSpace Set Filter Function TopologicalSpace
open scoped ENNReal Topology

noncomputable section
namespace PoissonGroups
namespace Config

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
  {η : Measure S} [IsFiniteMeasureOnCompacts η] {μ : Measure (Config S)} {a : ℝ}
  {e : ℕ → S ≃ₜ S} {U W : Set S}

def Escapes (η : Measure S) (e : ℕ → S ≃ₜ S) :=
  ∀ W : Set S, bounded W → ∀ᵐ z ∂η, ∀ᶠ n in atTop, e n z ∉ W

lemma Escapes.inter (esc : Escapes η e) (bu : bounded U) (mw : MeasurableSet W)
    (bw : bounded W) :
    Tendsto (fun n => η.real (U ∩ (e n ⁻¹' W))) atTop (𝓝 0) := by
  have : IsFiniteMeasure (η.restrict U) := isFiniteMeasure_restrict.mpr bu.ne_top
  let F (n : ℕ) := (e n ⁻¹' W).indicator (1 : S → ℝ)
  have me (n) : MeasurableSet (e n ⁻¹' W) := mw.preimage (e n).continuous.measurable
  have eq (n) : ∫ z, F n z ∂η.restrict U = η.real (U ∩ (e n ⁻¹' W)) := by
    unfold F
    rw [integral_indicator_one (me n),measureReal_restrict_apply (me n),
      inter_comm]
  have bd (n) : ∀ᵐ z ∂η.restrict U, ‖F n z‖ ≤ (1:ℝ) := by
    filter_upwards with z
    by_cases hz : z ∈ e n ⁻¹' W <;> simp [F,hz]
  have conv : ∀ᵐ z ∂η.restrict U, Tendsto (fun n => F n z) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_of_ae (esc W bw)] with z hz
    apply tendsto_const_nhds.congr'
    filter_upwards [hz] with n hn
    exact (Set.indicator_of_notMem (show z ∉ e n ⁻¹' W from hn) (1 : S → ℝ)).symm
  have lim := tendsto_integral_of_dominated_convergence (F := F)
    (f := fun _ => (0:ℝ)) (fun _ => (1:ℝ))
    (fun n => (measurable_one.indicator (me n)).aestronglyMeasurable)
    (integrable_const 1) bd conv
  simp_rw [eq,integral_zero] at lim
  exact lim

omit [BorelSpace S] [IsFiniteMeasureOnCompacts η] in
lemma Poisson.void_real (hm : Poisson η a μ) (mu : MeasurableSet U) (bu : bounded U) :
    μ.real (miss U) = Real.exp (-a * η.real U) := by
  rw [measureReal_def,hm.void _ mu bu,ENNReal.toReal_ofReal (Real.exp_pos _).le]

lemma Poisson.mix_void (hm : Poisson η a μ) (esc : Escapes η e)
    (mp : ∀ n, MeasurePreserving (e n) η η) (mu : MeasurableSet U) (bu : bounded U)
    (mw : MeasurableSet W) (bw : bounded W) :
    Mixing.Test μ (fun n => push (e n) ⁻¹' miss W) (μ.real (miss W)) (miss U) := by
  have me (n) := mw.preimage (mp n).measurable
  have eq (n) : μ.real (miss U ∩ (push (e n) ⁻¹' miss W)) =
      Real.exp (-a * (η.real U + η.real W - η.real (U ∩ (e n ⁻¹' W)))) := by
    rw [push_void,← miss_union,hm.void_real (mu.union (me n)) (bu.union (bw.pre (e n))),
      eq_sub_iff_add_eq.mpr (measureReal_union_add_inter (μ := η) (s := U)
        (me n) bu.ne_top (bw.pre (e n)).ne_top),(mp n).measureReal_preimage mw.nullMeasurableSet]
  unfold Mixing.Test
  simp_rw [eq]
  rw [hm.void_real mu bu,hm.void_real mw bw,← Real.exp_add,← mul_add]
  have conv : Tendsto (fun n => η.real U + η.real W - η.real (U ∩ (e n ⁻¹' W)))
      atTop (𝓝 (η.real U + η.real W)) := by
    simpa using (tendsto_const_nhds (x := η.real U + η.real W)).sub (esc.inter bu mw bw)
  exact (Real.continuous_exp.tendsto _).comp (tendsto_const_nhds.mul conv)

theorem Poisson.mix (hm : Poisson η a μ) (esc : Escapes η e)
    (mp : ∀ n, MeasurePreserving (e n) η η)
    (mw : MeasurableSet W) (bw : bounded W) {H : Set (Config S)} (mh : MeasurableSet H) :
    Mixing.Test μ (fun n => push (e n) ⁻¹' miss W) (μ.real (miss W)) H := by
  have := hm.probability
  have m := miss_meas mw bw
  refine Mixing.extend (gen := generators S) rfl generators_pi
    (fun n => (hm.mp (mp n)).measurable m)
    (fun n => (hm.mp (mp n)).measureReal_preimage m.nullMeasurableSet) ?_ mh
  rintro _ ⟨U,mu,bu,rfl⟩
  exact hm.mix_void esc mp mu bu mw bw

theorem Poisson.zero_one (hm : Poisson η a μ) (esc : Escapes η e)
    (mp : ∀ n, MeasurePreserving (e n) η η) {H : Set (Config S)} (mh : MeasurableSet H)
    (inv : ∀ n, ∀ᵐ X ∂μ, push (e n) X ∈ H ↔ X ∈ H) :
    (∀ᵐ X ∂μ, X ∈ H) ∨ (∀ᵐ X ∂μ, X ∉ H) := by
  have := hm.probability
  have tst : Mixing.Test μ (fun _ => H) (μ.real H) H := by
    refine Mixing.extend (gen := generators S) rfl generators_pi (fun _ => mh)
      (fun _ => rfl) ?_ mh
    rintro _ ⟨W,mw,bw,rfl⟩
    have eq (n) : μ.real (H ∩ (push (e n) ⁻¹' miss W)) = μ.real (miss W ∩ H) := by
      rw [inter_comm (miss W),← (hm.mp (mp n)).measureReal_preimage
        (mh.inter (miss_meas mw bw)).nullMeasurableSet,preimage_inter]
      apply measureReal_congr
      filter_upwards [inv n] with X hX
      exact and_congr hX.symm Iff.rfl
    have conv := hm.mix esc mp mw bw mh
    unfold Mixing.Test at conv ⊢
    simp_rw [eq] at conv
    rw [mul_comm]
    exact conv
  unfold Mixing.Test at tst
  simp only [inter_self] at tst
  have eq := tendsto_nhds_unique tst tendsto_const_nhds
  have z : μ.real H * (μ.real H - 1) = 0 := by
    rw [mul_sub,eq,mul_one,sub_self]
  rcases eq_zero_or_eq_zero_of_mul_eq_zero z with h|h
  · exact Or.inr (measure_eq_zero_iff_ae_notMem.mp ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp h))
  left
  have eq' : μ.real Hᶜ = 0 := by
    rw [probReal_compl_eq_one_sub mh,sub_eq_zero.mp h,sub_self]
  exact ae_iff.mpr ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp eq')

end Config
end PoissonGroups
