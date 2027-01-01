module

public import HazardInterior
public import HazardMoment

@[expose] public section

/-!
# A disjoint two-gap test inside each complete segment
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace RenewalSymmetry.Hazard
open Segment

variable {E : Type*} [MeasurableSpace E] {μ : Measure E} {L R : Set E}
  {len : E → ℝ} {z : ℝ}

def pairLaw (μ : Measure E) (L R : Set E) (len : E → ℝ) :=
  ((μ.prod μ).restrict (R ×ˢ L)ᶜ).map (fun v => len v.1 + len v.2)

def pairCost (L R : Set E) (len : E → ℝ) (z : ℝ) :=
  (R ×ˢ L)ᶜ.indicator (fun v => test z (len v.1 + len v.2))

lemma pair_meas (hl : Measurable len) : Measurable (fun v : E × E => len v.1 + len v.2) :=
  (hl.comp measurable_fst).add (hl.comp measurable_snd)

lemma cost_meas (l : MeasurableSet L) (r : MeasurableSet R) (hl : Measurable len) (z : ℝ) :
    Measurable (pairCost L R len z) :=
  ((test_meas _).comp (pair_meas hl)).indicator (r.prod l).compl

lemma pair_transform (l : MeasurableSet L) (r : MeasurableSet R) (hl : Measurable len) :
    ltVal z (pairLaw μ L R len) = ∫⁻ u, pairCost L R len z u ∂μ.prod μ := by
  rw [pairCost,lintegral_indicator (r.prod l).compl,ltVal,pairLaw,
    lintegral_map (test_meas z) (pair_meas hl)]

variable [IsProbabilityMeasure μ]

lemma two_integral {n : ℕ} {w : E × E → ℝ≥0∞} {g : (Fin n → E) → ℝ≥0∞}
    (hw : Measurable w) (hg : Measurable g) :
    (∫⁻ x, w (x 0,x (Fin.succ 0)) * g (fun i => x i.succ.succ) ∂prodLaw μ (n+2)) =
      (∫⁻ v, w v ∂μ.prod μ) * ∫⁻ y, g y ∂prodLaw μ n := by
  let h := measurePreserving_piFinSuccAbove (α := fun _ : Fin (n+2) => E) (fun _ => μ) 0
  let F (v : E × (Fin (n+1) → E)) :=
    w (v.1,v.2 0) * g (fun i => v.2 i.succ)
  have m : Measurable F := by unfold F;fun_prop
  have e := h.lintegral_comp (f := F) m
  simp only [MeasurableEquiv.piFinSuccAbove_apply,Fin.insertNthEquiv] at e
  refine Eq.trans e ?_
  rw [lintegral_prod _ m.aemeasurable,lintegral_prod _ hw.aemeasurable,
    ← lintegral_mul_const _ hw.lintegral_prod_right']
  apply lintegral_congr
  intro x
  exact integral_head (μ := μ) (f := fun y => w (x,y))
    (hw.comp (measurable_const.prodMk measurable_id)) hg

lemma pair_mass (hl : Measurable len) (l : MeasurableSet L) (r : MeasurableSet R)
    (pl : μ L ≠ 0) (pr : μ R ≠ 0) : pairLaw μ L R len univ < 1 := by
  rw [pairLaw,Measure.map_apply (pair_meas hl) MeasurableSet.univ,preimage_univ,
    Measure.restrict_apply_univ]
  apply lt_of_le_of_ne prob_le_one
  intro h
  have e := (prob_compl_eq_one_iff (r.prod l)).mp h
  rw [Measure.prod_prod] at e
  exact mul_ne_zero pr pl e

lemma pair_positive (hl : Measurable len) (p : ∀ᵐ x ∂μ, 0 < len x) :
    ∀ᵐ t ∂pairLaw μ L R len, 0 ≤ t := by
  rw [pairLaw,ae_map_iff (pair_meas hl).aemeasurable measurableSet_Ici]
  apply ae_restrict_of_ae
  rw [Measure.ae_prod_iff_ae_ae (p := fun v : E × E => 0 ≤ len v.1 + len v.2)
    (measurableSet_le measurable_const (pair_meas hl))]
  exact p.mono fun _ hx => p.mono fun _ hy => (add_pos hx hy).le

lemma pair_upper (hl : Measurable len) :
    ltVal z (pairLaw μ L R len) ≤ ltVal z (μ.map len) * ltVal z (μ.map len) := by
  rw [ltVal,pairLaw,lintegral_map (test_meas z) (pair_meas hl),ltVal,
    lintegral_map (test_meas z) hl]
  simp_rw [test_add]
  have m : Measurable (fun x => test z (len x)) := (test_meas z).comp hl
  rw [← lintegral_prod_mul m.aemeasurable m.aemeasurable]
  exact lintegral_mono' Measure.restrict_le_self le_rfl

def internalCost (L R : Set E) (len : E → ℝ) (z : ℝ) (n : ℕ) :=
  (inside L R n).indicator (fun x => test z (total len n x))

lemma internal_meas (l : MeasurableSet L) (r : MeasurableSet R) (hl : Measurable len) (n : ℕ) :
    Measurable (internalCost L R len z n) :=
  ((test_meas _).comp (total_meas hl n)).indicator (inside_meas l r n)

omit [MeasurableSpace E] in
lemma skip_two {n : ℕ} (x : Fin (n+2) → E) :
    internalCost L R len z (n+2) x ≤
      pairCost L R len z (x 0,x (Fin.succ 0)) *
        internalCost L R len z n (fun i => x i.succ.succ) := by
  unfold internalCost pairCost
  by_cases h : x ∈ inside L R (n+2)
  · have y : (x 0,x (Fin.succ 0)) ∈ (R ×ˢ L)ᶜ := h 0 (Fin.succ 0) rfl
    have t : (fun i : Fin n => x i.succ.succ) ∈ inside L R n := by
      intro i j e
      exact h i.succ.succ j.succ.succ (by simp [e])
    rw [indicator_of_mem h,indicator_of_mem y,indicator_of_mem t,← test_add]
    have e : total len (n+2) x = len (x 0) + len (x (Fin.succ 0)) +
        total len n (fun i => x i.succ.succ) := by
      unfold total
      rw [Fin.sum_univ_succ,Fin.sum_univ_succ,add_assoc (len (x 0))]
    rw [e]
  · rw [indicator_of_notMem h]
    exact bot_le

def expense (μ : Measure E) (L R : Set E) (len : E → ℝ) (z : ℝ) (n : ℕ) :=
  ∫⁻ x, internalCost L R len z n x ∂prodLaw μ n

lemma expense_step (l : MeasurableSet L) (r : MeasurableSet R) (hl : Measurable len) (n : ℕ) :
    expense μ L R len z (n+2) ≤ ltVal z (pairLaw μ L R len) * expense μ L R len z n := by
  rw [expense,expense,pair_transform l r hl,← two_integral (cost_meas l r hl z)
    (internal_meas l r hl n)]
  exact lintegral_mono fun x => skip_two x

end RenewalSymmetry.Hazard
