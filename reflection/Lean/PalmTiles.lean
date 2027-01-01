module

public import PalmEscape

@[expose] public section

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry.Palm


namespace Line

variable {A : Type*} {len : A → ℝ} {p : State A}

lemma change_strip (i : ℤ) : change len i p ∈ strip (roof len) ↔
    p.2 ∈ Ico (pos len p.1 i) (pos len p.1 (i+1)) := by
  change p.2 - pos len p.1 i ∈ Ico 0 (len (p.1 (i+0))) ↔ _
  rw [pos_succ, add_zero, mem_Ico, mem_Ico, sub_nonneg, sub_lt_iff_lt_add']

lemma sum_cut (hp : Good len p.1) (f : State A → ℝ≥0∞) :
    (∑' i, (strip (roof len)).indicator f (change len i p)) = f (center len p) := by
  rw [tsum_eq_single (index len p)]
  · exact indicator_of_mem ((change_strip _).mpr (index_hit hp)) _
  · intro j hj
    exact indicator_of_notMem (fun h => hj (interval_unique hp.mono ((change_strip _).mp h)
      (index_hit hp))) _

variable [MeasurableSpace A] {μ : Measure (Series A)} [IsProbabilityMeasure μ]

lemma change_mp (hl : Measurable len) (hμ : Invariant μ) (n : ℤ) :
    MeasurePreserving (change len n) (μ.prod volume) (μ.prod volume) :=
  (hμ n).skew_product (g := fun x r => r - pos len x n)
    (measurable_snd.sub ((pos_meas hl n).comp measurable_fst))
    (ae_of_all _ fun _ => map_sub_right_eq_self _ _)

abbrev bed (μ : Measure (Series A)) (len : A → ℝ) :=
  (μ.prod volume).restrict (strip (roof len))

/-- The translates of the strip partition the product space. Integrating
over the whole product can therefore be unfolded onto one strip. -/
theorem unfold_integral (hl : Measurable len) (hμ : Invariant μ) (hg : ∀ᵐ x ∂μ, Good len x)
    {f : State A → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p, ∑' i, f (change len i p) ∂bed μ len) = ∫⁻ p, f p ∂μ.prod volume := by
  let C := strip (roof len)
  have mC : MeasurableSet C := strip_meas (roof_meas hl)
  let h (i : ℤ) (p : State A) := C.indicator (fun _ => f p) (change len (-i) p)
  have mh (i : ℤ) : Measurable (h i) := by
    have he : h i = ((change len (-i)) ⁻¹' C).indicator f := rfl
    rw [he]
    exact hf.indicator ((change_mp hl hμ _).measurable mC)
  rw [lintegral_tsum]
  · calc
      _ = ∑' i, ∫⁻ p, h i p ∂μ.prod volume := by
        refine tsum_congr fun i => ?_
        rw [bed, ← lintegral_indicator mC, ← (change_mp hl hμ i).lintegral_comp (mh i)]
        refine lintegral_congr fun p => ?_
        simp only [h, change_add, add_neg_cancel]
        have he : change len 0 p = p := by simp [change]
        rw [he]
        simp only [indicator]
      _ = ∫⁻ p, ∑' i, h i p ∂μ.prod volume :=
        (lintegral_tsum fun i => (mh i).aemeasurable).symm
      _ = _ := by
        apply lintegral_congr_ae
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae hg] with p hp
        rw [← (Equiv.neg ℤ).tsum_eq (fun i => h i p)]
        simp only [h, Equiv.neg_apply, neg_neg]
        exact sum_cut (p := p) hp (fun _ => f p)
  · exact fun i => (hf.comp (change_mp hl hμ i).measurable).aemeasurable

/-- Any product symmetry permuting the changes of root acts on the strip.
The same argument handles translations and reversal, including marks. -/
theorem center_preserving (hl : Measurable len) (hμ : Invariant μ)
    (hg : ∀ᵐ x ∂μ, Good len x) {a : State A → State A}
    (ha : MeasurePreserving a (μ.prod volume) (μ.prod volume))
    (e : Equiv.Perm ℤ)
    (hc : ∀ p i, a (change len i p) = change len (e i) (a p)) :
    MeasurePreserving (center len ∘ a) (suspend μ (roof len)) (suspend μ (roof len)) := by
  have hm := (center_meas hl).comp ha.measurable
  refine ⟨hm, Measure.ext_of_lintegral _ fun f hf => ?_⟩
  rw [lintegral_map hf hm,suspend,lintegral_smul_measure,lintegral_smul_measure]
  congr 1
  let F := (strip (roof len)).indicator f
  have mF : Measurable F := hf.indicator (strip_meas (roof_meas hl))
  rw [← lintegral_indicator (strip_meas (roof_meas hl)) f,
    ← ha.lintegral_comp mF,
    ← unfold_integral hl hμ hg (f := fun p => F (a p)) (mF.comp ha.measurable)]
  apply lintegral_congr_ae
  have hgood : ∀ᵐ p ∂μ.prod (volume : Measure ℝ), Good len (a p).1 :=
    ha.quasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst.ae hg)
  filter_upwards [hgood.filter_mono ae_restrict_le] with p hp
  simp only [Function.comp_apply,hc]
  rw [e.tsum_eq (fun i => F (change len i (a p)))]
  exact (sum_cut (p := a p) hp f).symm

theorem stationary (hl : Measurable len) (hμ : Invariant μ) (hp : ∀ᵐ x ∂μ, 0 < roof len x) :
    (system hl).Stationary (suspend μ (roof len)) := by
  intro s
  have ha : MeasurePreserving (fun p : State A => (p.1,p.2+s)) (μ.prod volume) (μ.prod volume) :=
    (MeasurePreserving.id μ).prod (measurePreserving_add_right volume s)
  refine center_preserving hl hμ (good_ae hl hμ hp) ha (Equiv.refl ℤ) ?_
  intro p i
  simp only [change, Equiv.refl_apply]
  congr 1
  abel

lemma valid_ae (hl : Measurable len) (hμ : Invariant μ) (hp : ∀ᵐ x ∂μ, 0 < roof len x) :
    ∀ᵐ p ∂suspend μ (roof len), Valid len p :=
  suspend_ae μ (roof_meas hl) ((good_ae hl hμ hp).mono fun _ hx _ hr => ⟨hx,hr⟩)

end Line
end RenewalSymmetry.Palm
