module

public import ArrowIntegral

@[expose] public section

/-!
# Removing both prescribed end colours from a complete arrow segment
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace RenewalSymmetry.Hazard

open Segment

variable {E : Type*} [MeasurableSpace E] {μ : Measure E} {L R : Set E}
  {len : E → ℝ} {z : ℝ}

def inside (L R : Set E) (n : ℕ) : Set (Fin n → E) :=
  {x | ∀ i j : Fin n, j.val = i.val+1 → ¬(x i ∈ R ∧ x j ∈ L)}

lemma inside_meas (l : MeasurableSet L) (r : MeasurableSet R) (n : ℕ) :
    MeasurableSet (inside L R n) := by
  have ev (i : Fin n) : Measurable (fun x : Fin n → E => x i) := measurable_pi_apply _
  unfold inside
  simp only [Set.ofPred_forall]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
  exact MeasurableSet.iInter fun _ => ((ev i r).inter (ev j l)).compl

omit [MeasurableSpace E] in
lemma last_spec (sep : Disjoint L R) (n : ℕ) (x : Fin (n+1) → E) :
    x ∈ continuation L R (n+1) false ↔ x (Fin.last n) ∈ R ∧
      (fun i : Fin n => x i.castSucc) ∈ inside L R n := by
  rw [cont_spec sep]
  simp only [Bool.false_eq_true,false_implies,true_and]
  constructor
  · rintro ⟨e,h⟩
    refine ⟨e,fun i j a p => h i ⟨p.1,?_⟩⟩
    rw [show i.succ = j.castSucc from Fin.ext a.symm]
    exact p.2
  · rintro ⟨e,h⟩
    refine ⟨e,fun i p => ?_⟩
    by_cases a : i.succ = Fin.last n
    · exact disjoint_left.mp sep (a ▸ p.2) e
    have u : i.val+1 < n := by
      have b := lt_of_le_of_ne (Fin.le_last i.succ) a
      exact b
    let j : Fin n := ⟨i.val+1,u⟩
    apply h i j rfl
    exact ⟨p.1,show x j.castSucc ∈ L from (show i.succ = j.castSucc from Fin.ext rfl) ▸ p.2⟩

lemma integral_last [IsProbabilityMeasure μ] {n : ℕ}
    {f : E → ℝ≥0∞} {g : (Fin n → E) → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ x, f (x (Fin.last n)) * g (fun i => x i.castSucc) ∂prodLaw μ (n+1)) =
      (∫⁻ y, f y ∂μ) * ∫⁻ y, g y ∂prodLaw μ n := by
  let h := measurePreserving_piFinSuccAbove (α := fun _ : Fin (n+1) => E)
    (fun _ => μ) (Fin.last n)
  unfold prodLaw
  rw [← lintegral_prod_mul hf.aemeasurable hg.aemeasurable]
  have eq := h.lintegral_comp (f := fun y => f y.1 * g y.2)
    ((hf.comp measurable_fst).mul (hg.comp measurable_snd))
  simp only [MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv] at eq
  change (∫⁻ x, f (x (Fin.last n)) * g ((Fin.last n).removeNth x)
    ∂Measure.pi (fun _ : Fin (n+1) => μ)) = _ at eq
  simp only [Fin.removeNth_last] at eq
  exact eq

def total (len : E → ℝ) (n : ℕ) (x : Fin n → E) := ∑ i, len (x i)

lemma total_meas (hl : Measurable len) (n : ℕ) : Measurable (total len n) := by
  unfold total
  fun_prop

def interiorLaw (μ : Measure E) (L R : Set E) (len : E → ℝ) : Measure ℝ :=
  Measure.sum fun n => ((prodLaw μ n).restrict (inside L R n)).map (total len n)

lemma interior_transform (hl : Measurable len) :
    ltVal z (interiorLaw μ L R len) =
      ∑' n, ∫⁻ x in inside L R n, test z (total len n x) ∂prodLaw μ n := by
  rw [ltVal,interiorLaw,lintegral_sum_measure]
  exact tsum_congr fun n => lintegral_map (test_meas _) (total_meas hl n)

variable [IsProbabilityMeasure μ]

lemma interior_nonneg (hl : Measurable len) (p : ∀ᵐ x ∂μ, 0 < len x) :
    ∀ᵐ x ∂interiorLaw μ L R len, 0 ≤ x := by
  apply Measure.ae_sum_iff.mpr
  intro n
  rw [ae_map_iff (total_meas hl n).aemeasurable measurableSet_Ici]
  apply ae_restrict_of_ae
  have ev : ∀ᵐ x ∂prodLaw μ n, ∀ i, 0 < len (x i) := by
    apply ae_all_iff.mpr
    intro i
    exact ae_iff.mpr (Measure.pi_eval_preimage_null (fun _ : Fin n => μ)
      (i := i) (ae_iff.mp p))
  exact ev.mono fun _ hx => Finset.sum_nonneg (fun i _ => (hx i).le)

lemma right_integral (l : MeasurableSet L) (r : MeasurableSet R) (sep : Disjoint L R)
    (hl : Measurable len) (n : ℕ) :
    (∫⁻ x, segmentWeight L R len z (n+1) false x ∂prodLaw μ (n+1)) =
      (∫⁻ y in R, test z (len y) ∂μ) *
        ∫⁻ x in inside L R n, test z (total len n x) ∂prodLaw μ n := by
  rw [← lintegral_indicator (inside_meas l r n),← lintegral_indicator r]
  have e := integral_last (μ := μ) (((test_meas z).comp hl).indicator r)
    (((test_meas z).comp (total_meas hl n)).indicator (inside_meas l r n))
  refine Eq.trans ?_ e
  apply lintegral_congr
  intro x
  classical
  simp only [segmentWeight,indicator,last_spec sep,Function.comp_apply]
  split
  · rename_i h
    rw [ite_eq_left h.1,ite_eq_left h.2,Fin.sum_univ_castSucc,add_comm,test_add]
    rfl
  · split_ifs <;> simp_all only [not_true_eq_false,not_false_eq_true,not_and,
      zero_mul,mul_zero]
    tauto

theorem factor_transform (l : MeasurableSet L) (r : MeasurableSet R) (sep : Disjoint L R)
    (hl : Measurable len) :
    ltVal z (gaps μ L R len) =
      ltVal z (interiorLaw μ L R len) *
      (ltVal z ((μ.restrict L).map len) * ltVal z ((μ.restrict R).map len)) := by
  rw [duration_integral hl,interior_transform hl,ltVal,ltVal,lintegral_map (test_meas _) hl,
    lintegral_map (test_meas _) hl,← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro n
  rw [integrate_cut l r sep hl n,right_integral l r sep hl n]
  ac_rfl

end RenewalSymmetry.Hazard
