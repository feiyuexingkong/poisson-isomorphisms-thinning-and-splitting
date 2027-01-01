module

public import PalmCampbell

@[expose] public section

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry.Palm


variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

def normalize (μ : Measure X) : Measure X := (μ univ)⁻¹ • μ

def mean (μ : Measure X) (T : X → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (T x) ∂μ

/-- A strip in the product of the rooted space and the time line. -/
def strip (T : X → ℝ) := {p : X × ℝ | p.2 ∈ Ico 0 (T p.1)}

lemma strip_meas {T : X → ℝ} (hT : Measurable T) : MeasurableSet (strip T) :=
  (measurableSet_le measurable_const measurable_snd).inter
    (measurableSet_lt measurable_snd (hT.comp measurable_fst))

def fill (D : Points X) (T : X → ℝ) (f : X → ℝ≥0∞) (x : X) :=
  ∫⁻ r in Ico (0:ℝ) (T x), f (D.shift r x)

lemma fill_meas (D : Points X) {T : X → ℝ} {f : X → ℝ≥0∞}
    (hT : Measurable T) (hf : Measurable f) : Measurable (fill D T f) := by
  have h : fill D T f = fun x =>
      ∫⁻ r : ℝ, (strip T).indicator (fun p => f (D.shift p.2 p.1)) (x,r) := by
    funext x
    rw [fill, ← lintegral_indicator measurableSet_Ico]
    rfl
  rw [h]
  exact Measurable.lintegral_prod_right
    ((hf.comp (D.shift_meas.comp measurable_swap)).indicator (strip_meas hT))

lemma fill_one (D : Points X) (T : X → ℝ) (x : X) :
    fill D T (fun _ => 1) x = ENNReal.ofReal (T x) := by
  simp [fill, Real.volume_Ico]

namespace Points

variable (D : Points X) (P : Measure X)

/-- The reference points are the points accepted by a rooted event E.
The next-point distance T gives the unique left-closed segment covering 0. -/
def Covers (E : Set X) (T : X → ℝ) : Prop :=
  ∀ᵐ x ∂P, ∃! i, D.root x i ∈ E ∧ -D.atIndex x i ∈ Ico 0 (T (D.root x i))

def selected (E : Set X) := normalize ((D.raw P).restrict E)

/-- Intensity and conditioning under a change to a reference subset. -/
theorem change_reference {E : Set X} (h0 : D.intensity P ≠ 0) (ht : D.intensity P ≠ ∞) :
    D.raw P E = D.intensity P * D.typical P E ∧
    D.selected P E = normalize ((D.typical P).restrict E) := by
  have he : D.raw P E = D.intensity P * D.typical P E := by
    rw [typical, smul_apply, smul_eq_mul, ENNReal.mul_inv_cancel_left h0 ht]
  refine ⟨he,?_⟩
  unfold selected normalize
  rw [Measure.restrict_apply_univ, Measure.restrict_apply_univ, he,
    ENNReal.mul_inv (.inl h0) (.inl ht), mul_comm, ← smul_smul]
  congr 1
  rw [typical, Measure.restrict_smul]


/-- Unnormalized inversion. This includes all selected points with no
moment or normalization assumptions. -/
theorem inversion_raw [SFinite P] (hs : D.Stationary P) (he : D.Equivariant P)
    {E : Set X} {T : X → ℝ} (hE : MeasurableSet E) (hT : Measurable T)
    (hc : D.Covers P E T) {f : X → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x ∂P) = ∫⁻ x in E, fill D T f x ∂D.raw P := by
  let S := {p : ℝ × X | p.2 ∈ E ∧ -p.1 ∈ Ico 0 (T p.2)}
  let q := S.indicator (fun p => f (D.shift (-p.1) p.2))
  have hS : MeasurableSet S := (measurable_snd hE).inter
    ((measurable_snd.prodMk measurable_fst.neg) (strip_meas hT))
  have hq : Measurable q :=
    (hf.comp (D.shift_meas.comp (measurable_fst.neg.prodMk measurable_snd))).indicator hS
  refine Eq.trans ?_ ((D.campbell P hs he hq).trans ?_)
  · apply lintegral_congr_ae
    filter_upwards [he,hc] with x hx hx'
    obtain ⟨i,hi,hu⟩ := hx'
    rw [tsum_eq_single i]
    · rw [show q (D.atIndex x i, D.root x i) = f (D.shift (-D.atIndex x i) (D.root x i))
            from indicator_of_mem hi _]
      simp only [root, hx.1, add_neg_cancel, hx.2.1]
    · exact fun j hj => indicator_of_notMem (fun hj' => hj (hu j hj')) _
  · rw [← lintegral_indicator hE]
    refine lintegral_congr fun x => ?_
    rw [← lintegral_neg_eq_self (fun y => q (y,x))]
    by_cases hx : x ∈ E
    · rw [indicator_of_mem hx, fill, ← lintegral_indicator measurableSet_Ico]
      refine lintegral_congr fun r => ?_
      simp only [q,indicator,S,mem_ofPred_eq,neg_neg,hx,true_and]
    · rw [indicator_of_notMem hx]
      simp only [q,indicator,S,mem_ofPred_eq,hx,false_and,↓reduceIte,lintegral_zero]

theorem mean_selected [IsProbabilityMeasure P] (hs : D.Stationary P)
    (he : D.Equivariant P) {E : Set X} {T : X → ℝ} (hE : MeasurableSet E)
    (hT : Measurable T) (hc : D.Covers P E T) :
    mean (D.selected P E) T = (D.raw P E)⁻¹ := by
  have h := D.inversion_raw P hs he hE hT hc (measurable_const (a := (1:ℝ≥0∞)))
  simp only [fill_one, lintegral_const, measure_univ, one_mul] at h
  rw [mean, selected, normalize, lintegral_smul_measure, smul_eq_mul, Measure.restrict_apply_univ, ← h, mul_one]

theorem inversion [IsProbabilityMeasure P] (hs : D.Stationary P) (he : D.Equivariant P)
    {E : Set X} {T : X → ℝ} (hE : MeasurableSet E) (hT : Measurable T)
    (hc : D.Covers P E T) (h0 : D.raw P E ≠ 0) (ht : D.raw P E ≠ ∞)
    {f : X → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x ∂P) = (∫⁻ x, fill D T f x ∂D.selected P E) / mean (D.selected P E) T := by
  rw [D.mean_selected P hs he hE hT hc, D.inversion_raw P hs he hE hT hc hf, selected, normalize,
    lintegral_smul_measure, smul_eq_mul, Measure.restrict_apply_univ, ENNReal.div_eq_inv_mul, inv_inv,
    ENNReal.mul_inv_cancel_left h0 ht]

end Points
end RenewalSymmetry.Palm
