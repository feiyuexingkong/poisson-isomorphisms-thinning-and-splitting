module

public import TwoArrows
public import SegmentSymmetry
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry.Segment

variable {E : Type*} [MeasurableSpace E] {L R : Set E} {μ : Measure E}

/-- A continuation may stop exactly when its last arrow points right. -/
def continuation (L R : Set E) : (n : ℕ) → Bool → Set (Fin n → E)
  | 0, p => { _x | p = true }
  | n+1, p => { x | ((x 0 ∈ R ∧ (fun i : Fin n => x i.succ) ∈ continuation L R n true) ∨
    (x 0 ∉ R ∧ (p = true → x 0 ∉ L) ∧
      (fun i : Fin n => x i.succ) ∈ continuation L R n false)) }

omit [MeasurableSpace E] in
lemma cont_spec (sep : Disjoint L R) (n : ℕ) (p : Bool) (x : Fin (n+1) → E) :
    x ∈ continuation L R (n+1) p ↔
      (p = true → x 0 ∉ L) ∧ x (Fin.last n) ∈ R ∧
      ∀ i : Fin n, ¬ (x i.castSucc ∈ R ∧ x i.succ ∈ L) := by
  induction n generalizing p with
  | zero =>
    simp [continuation, Fin.last_zero]
    exact fun h _ => disjoint_left.mp sep.symm h
  | succ n ih =>
    rw [continuation]
    simp only [mem_ofPred_eq, ih, Fin.forall_fin_succ, Fin.castSucc_zero,
      Fin.succ_last, Fin.castSucc_succ]
    have r : x 0 ∈ R → x 0 ∉ L := fun h => disjoint_left.mp sep.symm h
    simp only [Bool.false_eq_true, false_implies, forall_const, true_and]
    tauto

omit [MeasurableSpace E] in
lemma good_iff_tail (sep : Disjoint L R) (n : ℕ) (x : Fin (n+2) → E) :
    x ∈ good L R n ↔
      x 0 ∈ L ∧ (fun i : Fin (n+1) => x i.succ) ∈ continuation L R (n+1) false := by
  rw [cont_spec sep]
  change (_ ∧ _ ∧ ∀ i : Fin (n+1), _) ↔ _
  rw [Fin.forall_fin_succ]
  simp only [Fin.succ_last, Fin.castSucc_succ, Fin.castSucc_zero, Bool.false_eq_true,
    false_implies, true_and]
  have l : x 0 ∈ L → x 0 ∉ R := fun h => disjoint_left.mp sep h
  tauto

lemma cont_meas (l : MeasurableSet L) (r : MeasurableSet R) (n : ℕ) (p : Bool) :
    MeasurableSet (continuation L R n p) := by
  induction n generalizing p with
  | zero => cases p <;> simp [continuation]
  | succ n ih =>
    have ht : Measurable (fun (x : Fin (n+1) → E) (i : Fin n) => x i.succ) := by fun_prop
    have ev : Measurable (fun x : Fin (n+1) → E => x 0) := measurable_pi_apply _
    have b : MeasurableSet {x : Fin (n+1) → E | p = true → x 0 ∉ L} := by
      cases p
      · simp
      · simp only [forall_const]; exact (ev l).compl
    rw [continuation]
    exact ((ev r).inter (ht (ih true))).union ((ev r).compl.inter (b.inter (ht (ih false))))

abbrev prodLaw (μ : Measure E) (n : ℕ) := Measure.pi (fun _ : Fin n => μ)

lemma integral_head [IsProbabilityMeasure μ] {n : ℕ}
    {f : E → ℝ≥0∞} {g : (Fin n → E) → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ x, f (x 0) * g (fun i => x i.succ) ∂prodLaw μ (n+1)) =
      (∫⁻ y, f y ∂μ) * ∫⁻ y, g y ∂prodLaw μ n := by
  let h := measurePreserving_piFinSuccAbove (α := fun _ : Fin (n+1) => E)
    (fun _ => μ) 0
  unfold prodLaw
  rw [← lintegral_prod_mul hf.aemeasurable hg.aemeasurable]
  have eq := h.lintegral_comp (f := fun y => f y.1 * g y.2)
    ((hf.comp measurable_fst).mul (hg.comp measurable_snd))
  simp only [MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv] at eq
  exact eq

def mask (L R : Set E) (p : Bool) := {x | x ∉ R ∧ (p = true → x ∉ L)}

lemma mask_meas (l : MeasurableSet L) (r : MeasurableSet R) (p : Bool) :
    MeasurableSet (mask L R p) := by
  cases p
  · simp only [mask, Bool.false_eq_true, false_implies, and_true]; exact r.compl
  · simp only [mask, forall_const]; exact r.compl.inter l.compl

def segmentWeight (L R : Set E) (len : E → ℝ) (z : ℝ) (n : ℕ) (p : Bool) :=
  (continuation L R n p).indicator fun x => test z (∑ i, len (x i))

variable {len : E → ℝ} {z : ℝ}

lemma weight_meas (l : MeasurableSet L) (r : MeasurableSet R) (hl : Measurable len)
    (n : ℕ) (p : Bool) : Measurable (segmentWeight L R len z n p) :=
  ((test_meas z).comp (show Measurable (fun x : Fin n → E => ∑ i, len (x i)) by fun_prop)).indicator
    (cont_meas l r n p)

omit [MeasurableSpace E] in
lemma weight_step (n : ℕ) (p : Bool) (x : Fin (n+1) → E) :
    segmentWeight L R len z (n+1) p x =
      (mask L R p).indicator (fun e => test z (len e)) (x 0) *
        segmentWeight L R len z n false (fun i => x i.succ) +
      R.indicator (fun e => test z (len e)) (x 0) *
        segmentWeight L R len z n true (fun i => x i.succ) := by
  classical
  unfold segmentWeight
  rw [continuation]
  by_cases hr : x 0 ∈ R
  · simp [indicator, mask, hr, Fin.sum_univ_succ, test_add, mul_ite]
  · by_cases h : p = true → x 0 ∉ L
    · simp [indicator, mask, hr, Fin.sum_univ_succ, test_add, mul_ite]
      split_ifs <;> tauto
    · simp [indicator, mask, hr, h]

variable [IsProbabilityMeasure μ] {m d : ℝ}

/-- The two types of continuation have the same total weights as the two
states of the finite word recursion, for every number of remaining gaps. -/
theorem weight_integral (l : MeasurableSet L) (r : MeasurableSet R) (hl : Measurable len)
    (hm : 0 ≤ m) (hd : 0 ≤ d)
    (hr : (∫⁻ x in R, test z (len x) ∂μ) = ENNReal.ofReal m)
    (hc : ∀ p, (∫⁻ x in mask L R p, test z (len x) ∂μ) =
      ENNReal.ofReal (d + if p then 0 else m)) (n : ℕ) (p : Bool) :
    (∫⁻ x, segmentWeight L R len z n p x ∂prodLaw μ n) =
      ENNReal.ofReal (walk m d n p) := by
  induction n generalizing p with
  | zero => cases p <;> simp [init, segmentWeight, continuation, test, prodLaw]
  | succ n ih =>
    have hf : Measurable (fun x => test z (len x)) := (test_meas z).comp hl
    have tail : Measurable (fun (x : Fin (n+1) → E) (i : Fin n) => x i.succ) := by fun_prop
    have hw (s : Bool) := weight_meas (z := z) l r hl n s
    have h1 := hf.indicator (mask_meas l r p)
    have h2 := hf.indicator r
    have a : Measurable (fun x : Fin (n+1) → E =>
        (mask L R p).indicator (fun e => test z (len e)) (x 0) *
          segmentWeight L R len z n false (fun i => x i.succ)) :=
      (h1.comp (measurable_pi_apply _)).mul ((hw false).comp tail)
    simp_rw [weight_step]
    rw [lintegral_add_left a, integral_head h1 (hw false), integral_head h2 (hw true),
      lintegral_indicator (mask_meas l r p), lintegral_indicator r, hc, hr, ih, ih, step]
    have pos : 0 ≤ d + if p then 0 else m := by split <;> positivity
    rw [ENNReal.ofReal_add (mul_nonneg pos (bounds hm hd n false).1)
      (mul_nonneg hm (bounds hm hd n true).1), ENNReal.ofReal_mul pos,
      ENNReal.ofReal_mul hm]

def gaps (μ : Measure E) (L R : Set E) (len : E → ℝ) :=
  (law μ L R).map (duration len)

lemma gaps_positive (hl : Measurable len) (pos : ∀ᵐ x ∂μ, 0 < len x) (L R : Set E) :
    ∀ᵐ x ∂gaps μ L R len, 0 < x := by
  rw [gaps,ae_map_iff (duration_meas hl).aemeasurable measurableSet_Ioi]
  apply Measure.ae_sum_iff.mpr
  intro n
  rw [ae_map_iff (p := fun u => 0 < duration len u) (mk_meas n).aemeasurable
    ((duration_meas hl) measurableSet_Ioi)]
  apply ae_restrict_of_ae
  have ev : ∀ᵐ x ∂prodLaw μ (n+2), ∀ i, 0 < len (x i) := by
    apply ae_all_iff.mpr
    intro i
    exact ae_iff.mpr (Measure.pi_eval_preimage_null (fun _ : Fin (n+2) => μ)
      (i := i) (ae_iff.mp pos))
  exact ev.mono fun _ hx => Finset.sum_pos (fun i _ => hx i) Finset.univ_nonempty

lemma integrate_cut (l : MeasurableSet L) (r : MeasurableSet R) (sep : Disjoint L R)
    (hl : Measurable len) (n : ℕ) :
    (∫⁻ x in good L R n, test z (∑ i, len (x i)) ∂prodLaw μ (n+2)) =
      (∫⁻ x in L, test z (len x) ∂μ) *
       ∫⁻ x, segmentWeight L R len z (n+1) false x ∂prodLaw μ (n+1) := by
  have hf : Measurable (fun x => test z (len x)) := (test_meas z).comp hl
  rw [← lintegral_indicator (good_meas l r n), ← lintegral_indicator l]
  have k := integral_head (μ := μ) (hf.indicator l)
    (weight_meas (z := z) l r hl (n+1) false)
  refine Eq.trans ?_ k
  apply lintegral_congr
  intro x
  classical
  by_cases h : x 0 ∈ L
  · simp [indicator, good_iff_tail sep, Fin.sum_univ_succ, test_add, segmentWeight, h, mul_ite]
  · simp [indicator, good_iff_tail sep, h]

omit [IsProbabilityMeasure μ] in
lemma duration_integral (hl : Measurable len) :
    ltVal z (gaps μ L R len) =
       ∑' n, ∫⁻ x in good L R n, test z (∑ i, len (x i)) ∂prodLaw μ (n+2) := by
  rw [ltVal, gaps, lintegral_map (test_meas z) (duration_meas hl), law, lintegral_sum_measure]
  apply tsum_congr
  intro n
  have hf : Measurable (fun u => test z (duration len u)) := (test_meas z).comp (duration_meas hl)
  rw [lintegral_map hf (mk_meas n)]
  rfl

lemma expand_aux (s : ℕ → ℝ) (hs : Summable s) (h0 : s 0 = 0)
    (pos : ∀ n, 0 ≤ s n) (hm : 0 ≤ m) :
    ENNReal.ofReal (m * ∑' i, s i) =
      ∑' n, ENNReal.ofReal m * ENNReal.ofReal (s (n+1)) := by
  have ht : Summable (fun i => s (i+1)) := (summable_nat_add_iff 1).mpr hs
  rw [hs.tsum_eq_zero_add, h0, zero_add, ENNReal.ofReal_mul hm,
    ENNReal.ofReal_tsum_of_nonneg (fun i => pos (i+1)) ht, ENNReal.tsum_mul_left]

lemma block_expand (hm : 0 ≤ m) (hd : 0 ≤ d) (ht : 2*m+d < 1) :
    ENNReal.ofReal (block m d) =
      ∑' n, ENNReal.ofReal m * ENNReal.ofReal (walk m d (n+1) false) :=
  expand_aux (fun i => walk m d i false) (sums hm hd ht false)
    (init m d false) (fun i => (bounds hm hd i false).1) hm

theorem gaps_transform (l : MeasurableSet L) (r : MeasurableSet R)
    (sep : Disjoint L R) (hl : Measurable len) (hm : 0 ≤ m) (hd : 0 ≤ d)
    (ht : 2*m+d < 1) (ha : (∫⁻ x in L, test z (len x) ∂μ) = ENNReal.ofReal m)
    (hr : (∫⁻ x in R, test z (len x) ∂μ) = ENNReal.ofReal m)
    (hc : ∀ p, (∫⁻ x in mask L R p, test z (len x) ∂μ) =
      ENNReal.ofReal (d + if p then 0 else m)) :
    ltVal z (gaps μ L R len) = ENNReal.ofReal (block m d) := by
  refine (duration_integral hl).trans (Eq.trans ?_ (block_expand hm hd ht).symm)
  apply tsum_congr
  intro n
  exact (integrate_cut (z := z) (μ := μ) l r sep hl n).trans
    (congrArg₂ (· * ·) ha (weight_integral l r hl hm hd hr hc (n+1) false))

end RenewalSymmetry.Segment
