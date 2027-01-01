module

public import HazardFirst
public import Mathlib.MeasureTheory.Measure.SubFinite

@[expose] public section

/-!
# A comparison principle for the renewal equation

For finite measures the positive part of the difference is contracted
by convolution with a subprobability of mass strictly less than one.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace RenewalSymmetry.Hazard

variable {A B U V : Measure ℝ}

lemma conv_mass (A B : Measure ℝ) [SFinite B] :
    (A ∗ B) univ = A univ * B univ := by
  rw [Measure.conv,Measure.map_apply (by fun_prop) MeasurableSet.univ,preimage_univ]
  simpa using (Measure.prod_prod (μ := A) (ν := B) (s := univ) (t := univ))

lemma mono_conv [SFinite V] (B : Measure ℝ) (h : U ≤ V) : B ∗ U ≤ B ∗ V :=
  Measure.map_mono (Measure.prod_mono le_rfl h) (by fun_prop)

lemma first_equation (A B : Measure ℝ) [IsFiniteMeasure A] [IsFiniteMeasure B] :
    firstLaw A B = A + B ∗ firstLaw A B := by
  have f (n : ℕ) : IsFiniteMeasure (terms A B n) := by
    induction n with
    | zero => exact inferInstanceAs (IsFiniteMeasure A)
    | succ n ih => rw [terms]; infer_instance
  have : SFinite (firstLaw A B) := by unfold firstLaw;infer_instance
  rw [Measure.conv_comm]
  ext1 s hs
  have m : Measurable (s.indicator (1 : ℝ → ℝ≥0∞)) := measurable_const.indicator hs
  have e : (firstLaw A B ∗ B) s = ∑' n, terms A B (n+1) s := by
    rw [← lintegral_indicator_one hs,Measure.lintegral_conv m,firstLaw,lintegral_sum_measure]
    apply tsum_congr
    intro n
    rw [terms,← lintegral_indicator_one (μ := terms A B n ∗ B) hs,Measure.lintegral_conv m]
  rw [add_apply,e,firstLaw,Measure.sum_apply _ hs]
  exact tsum_eq_zero_add' CompleteLattice.summable

variable [IsFiniteMeasure B] [IsFiniteMeasure U] [IsFiniteMeasure V]

omit [IsFiniteMeasure B] in
lemma contraction (small : B univ < 1) (h : U ≤ B ∗ (U - V) + V) : U ≤ V := by
  have b := Measure.sub_le_of_le_add h
  have c : U - V = 0 := by
    apply Measure.measure_univ_eq_zero.mp
    by_contra k
    have q := ENNReal.mul_lt_mul_left k (measure_ne_top _ _) small
    rw [one_mul,← conv_mass] at q
    exact q.not_ge (b univ)
  have a := (Measure.sub_le_iff_le_add (μ := U) (ν := V) (ξ := 0)).mp c.le
  rwa [zero_add] at a

theorem upper_comparison (small : B univ < 1) (eq : U = A + B ∗ U)
    (upper : A + B ∗ V ≤ V) : U ≤ V := by
  apply contraction small
  have m : U ≤ U - V + V := Measure.sub_le_iff_le_add.mp le_rfl
  calc
    U = A + B ∗ U := eq
    _ ≤ A + B ∗ (U - V + V) := add_le_add le_rfl (mono_conv B m)
    _ = B ∗ (U - V) + (A + B ∗ V) := by rw [Measure.conv_add,add_left_comm]
    _ ≤ _ := add_le_add le_rfl upper

theorem lower_comparison (small : B univ < 1) (sub : B ∗ V ≤ V)
    {s : Set ℝ} (ms : MeasurableSet s) (early : U.restrict s ≤ V.restrict s)
    (late : U.restrict sᶜ ≤ (B ∗ U).restrict sᶜ) : U ≤ V := by
  apply contraction small
  have m : U ≤ U - V + V := Measure.sub_le_iff_le_add.mp le_rfl
  have t : B ∗ U ≤ B ∗ (U-V) + V := by
    refine (mono_conv B m).trans ?_
    rw [Measure.conv_add]
    exact add_le_add le_rfl sub
  have u : V ≤ B ∗ (U-V) + V := Measure.le_add_left le_rfl
  have v := add_le_add (early.trans (Measure.restrict_mono subset_rfl u))
    (late.trans (Measure.restrict_mono subset_rfl t))
  rwa [Measure.restrict_add_restrict_compl ms,Measure.restrict_add_restrict_compl ms] at v

end RenewalSymmetry.Hazard
