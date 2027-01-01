module

public import PalmInversion

@[expose] public section

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry.Palm


variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Keep the whole rooted record and the distance from its left endpoint. -/
def suspend (μ : Measure X) (T : X → ℝ) : Measure (X × ℝ) :=
  (mean μ T)⁻¹ • (μ.prod volume).restrict (strip T)

variable (μ : Measure X) {T : X → ℝ}

lemma fiber_meas (hT : Measurable T) {f : X × ℝ → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun x => ∫⁻ r in Ico (0:ℝ) (T x), f (x,r) := by
  simp_rw [← lintegral_indicator measurableSet_Ico]
  exact Measurable.lintegral_prod_right (hf.indicator (strip_meas hT))

lemma suspend_integral (hT : Measurable T) {f : X × ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p, f p ∂suspend μ T) =
      (∫⁻ x, ∫⁻ r in Ico (0:ℝ) (T x), f (x,r) ∂volume ∂μ) / mean μ T := by
  rw [suspend, lintegral_smul_measure, smul_eq_mul, ENNReal.div_eq_inv_mul,
    ← lintegral_indicator (strip_meas hT),
    lintegral_prod _ (hf.indicator (strip_meas hT)).aemeasurable]
  congr 1
  refine lintegral_congr fun x => ?_
  rw [← lintegral_indicator measurableSet_Ico]
  rfl

lemma suspend_probability (hT : Measurable T) (h0 : mean μ T ≠ 0) (ht : mean μ T ≠ ∞) :
    IsProbabilityMeasure (suspend μ T) := by
  have h := suspend_integral μ hT (measurable_const (a := (1:ℝ≥0∞)))
  simp only [lintegral_const, one_mul, Measure.restrict_apply_univ, Real.volume_Ico, sub_zero] at h
  exact ⟨h.trans (ENNReal.div_self h0 ht)⟩

lemma suspend_ae (hT : Measurable T) {p : X × ℝ → Prop}
    (hp : ∀ᵐ x ∂μ, ∀ r ∈ Ico (0:ℝ) (T x), p (x,r)) : ∀ᵐ z ∂suspend μ T, p z := by
  apply Measure.ae_smul_measure
  rw [ae_restrict_iff' (strip_meas hT)]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hp] with z hz
  exact hz z.2

variable {μ} {ν : Measure Y} {S : Y → ℝ}

lemma mean_of_mp {F : X → Y} (hF : MeasurePreserving F μ ν) (hS : Measurable S)
    (h : ∀ᵐ x ∂μ, S (F x) = T x) : mean μ T = mean ν S := by
  rw [mean, mean, ← hF.lintegral_comp hS.ennreal_ofReal]
  exact lintegral_congr_ae (h.mono fun x hx => congrArg ENNReal.ofReal hx.symm)

/-- A rooted change of records preserving the roof transports the whole
suspension. In particular it transports the length bias as well as the phase. -/
theorem suspend_map {F : X → Y} (hF : MeasurePreserving F μ ν)
    (hT : Measurable T) (hS : Measurable S) (h : ∀ᵐ x ∂μ, S (F x) = T x) :
    MeasurePreserving (fun p => (F p.1,p.2)) (suspend μ T) (suspend ν S) := by
  have m : Measurable (fun p : X × ℝ => (F p.1,p.2)) :=
    (hF.measurable.comp measurable_fst).prodMk measurable_snd
  refine ⟨m, Measure.ext_of_lintegral _ fun f hf => ?_⟩
  rw [lintegral_map hf m, suspend_integral μ hT (f := fun p => f (F p.1,p.2)) (hf.comp m), suspend_integral ν hS hf,
    ← hF.lintegral_comp (fiber_meas hS hf), mean_of_mp hF hS h]
  congr 1
  exact lintegral_congr_ae (h.mono fun x hx => by simp only [hx])


/-- Compare two maps on the suspended samples without a choice of a
global inverse or an exceptional set depending on the time parameter. -/
theorem carry {V W : Type*} [MeasurableSpace V] [MeasurableSpace W]
    {P : Measure V} {Q : Measure W}
    {a : X × ℝ → V} {b : Y × ℝ → W}
    (ha : MeasurePreserving a (suspend μ T) P)
    (hb : MeasurePreserving b (suspend ν S) Q)
    {F : X → Y} (hF : MeasurePreserving F μ ν)
    (hT : Measurable T) (hS : Measurable S) (h : ∀ᵐ x ∂μ, S (F x) = T x)
    {f : V → W} (hf : Measurable f)
    (hc : ∀ᵐ x ∂μ, ∀ r ∈ Ico (0:ℝ) (T x), f (a (x,r)) = b (F x,r)) :
    MeasurePreserving f P Q := by
  have k := hb.comp (suspend_map hF hT hS h)
  refine ⟨hf,?_⟩
  rw [← ha.map_eq, Measure.map_map hf ha.measurable]
  exact (Measure.map_congr (suspend_ae μ hT hc)).trans k.map_eq

namespace Points

variable (D : Points X) (P : Measure X)

def realize (p : X × ℝ) := D.shift p.2 p.1

@[fun_prop] lemma realize_meas : Measurable D.realize := D.shift_meas.comp measurable_swap

theorem realize_selected [IsProbabilityMeasure P] (hs : D.Stationary P)
    (he : D.Equivariant P) {E : Set X} (hE : MeasurableSet E) (hT : Measurable T)
    (hc : D.Covers P E T) (h0 : D.raw P E ≠ 0) (ht : D.raw P E ≠ ∞) :
    MeasurePreserving D.realize (suspend (D.selected P E) T) P := by
  refine ⟨D.realize_meas, Measure.ext_of_lintegral _ fun f hf => ?_⟩
  rw [lintegral_map hf D.realize_meas, suspend_integral _ hT (f := fun p => f (D.realize p)) (hf.comp D.realize_meas)]
  exact (D.inversion P hs he hE hT hc h0 ht hf).symm


/-- Palm transport at preserved reference points entails transport of
the stationary records. The shift identity is simultaneous in the phase. -/
theorem pushforward [IsProbabilityMeasure P] (hs : D.Stationary P)
    (he : D.Equivariant P) {E : Set X} (hE : MeasurableSet E) (hT : Measurable T)
    (hc : D.Covers P E T) (h0 : D.raw P E ≠ 0) (ht : D.raw P E ≠ ∞)
    (D' : Points Y) (Q : Measure Y) [IsProbabilityMeasure Q]
    (hs' : D'.Stationary Q) (he' : D'.Equivariant Q)
    {E' : Set Y} (hE' : MeasurableSet E') (hS : Measurable S)
    (hc' : D'.Covers Q E' S) (h0' : D'.raw Q E' ≠ 0) (ht' : D'.raw Q E' ≠ ∞)
    {f : X → Y} (hf : MeasurePreserving f (D.selected P E) (D'.selected Q E'))
    (h : ∀ᵐ x ∂D.selected P E, S (f x) = T x)
    (hshift : ∀ᵐ x ∂D.selected P E, ∀ r : ℝ, f (D.shift r x) = D'.shift r (f x)) :
    MeasurePreserving f P Q :=
  carry (D.realize_selected P hs he hE hT hc h0 ht)
    (D'.realize_selected Q hs' he' hE' hS hc' h0' ht') hf hT hS h hf.measurable
    (hshift.mono fun _ hx r _ => hx r)

end Points
end RenewalSymmetry.Palm
