module

public import HazardPairs
public import HazardSegments

@[expose] public section

/-!
# Exponential moments of actual segment lengths

The unrestricted two-gap test misses a boundary with probability strictly
below one. Its exponentially weighted mass is still below one for a small
positive exponent. Discarding all other tests gives a geometric upper bound.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace RenewalSymmetry.Hazard
open Segment

lemma sum_two_step {w : ℕ → ℝ≥0∞} {q : ℝ≥0∞} (hq : q < 1)
    (w0 : w 0 ≠ ∞) (w1 : w 1 ≠ ∞) (h : ∀ n, w (n+2) ≤ q * w n) :
    (∑' n, w n) ≠ ∞ := by
  let v := ∑' n : ℕ, q^n
  let u := v * (w 1 + w 0)
  have fv : v ≠ ∞ := (tsum_geometric_lt_top.mpr hq).ne
  have fu : u ≠ ∞ := ENNReal.mul_ne_top fv (ENNReal.add_ne_top.mpr ⟨w1,w0⟩)
  have eq : q*u + w 1 + w 0 = u := by
    have ev : q*v + 1 = v := by
      unfold v
      rw [← ENNReal.tsum_mul_left]
      simp_rw [← pow_succ']
      exact (add_comm _ _).trans (by
        simpa only [pow_zero] using (tsum_eq_zero_add'
          (f := fun n : ℕ => q^n) CompleteLattice.summable).symm)
    unfold u
    rw [← mul_assoc,add_assoc,← add_one_mul,ev]
  apply ne_top_of_le_ne_top fu
  apply ENNReal.tsum_le_of_sum_range_le
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 =>
      simp only [Finset.range_one,Finset.sum_singleton]
      exact (le_add_self).trans_eq eq
    | n+2 =>
      rw [Finset.sum_range_succ',Finset.sum_range_succ']
      have m : (∑ k ∈ Finset.range n, w (k+1+1)) ≤ q*u := by
        refine (Finset.sum_le_sum (fun k _ => h k)).trans ?_
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (ih n (by omega)) bot_le
      exact (add_le_add (add_le_add m le_rfl) le_rfl).trans_eq eq

variable {E : Type*} [MeasurableSpace E] {μ : Measure E} {L R : Set E}
  {len : E → ℝ} {z : ℝ} [IsProbabilityMeasure μ]

lemma unrestricted_cost (hl : Measurable len) (n : ℕ) :
    (∫⁻ x, test z (total len n x) ∂prodLaw μ n) = ltVal z (μ.map len) ^ n := by
  induction n with
  | zero => simp [prodLaw,total,test]
  | succ n ih =>
    rw [pow_succ',← ih,ltVal,lintegral_map (test_meas z) hl]
    have m : Measurable (fun x => test z (len x)) := (test_meas z).comp hl
    have v : Measurable (fun x => test z (total len n x)) := (test_meas z).comp (total_meas hl n)
    refine Eq.trans ?_ (integral_head (μ := μ) m v)
    apply lintegral_congr
    intro x
    rw [total,Fin.sum_univ_succ,test_add]
    rfl

lemma expense_finite (hl : Measurable len) (fin : ltVal z (μ.map len) ≠ ∞) (n : ℕ) :
    expense μ L R len z n ≠ ∞ := by
  apply ne_top_of_le_ne_top (ENNReal.pow_ne_top fin (n := n))
  rw [← unrestricted_cost hl]
  exact lintegral_mono (indicator_le_self _ _)

lemma interior_moment (c : Colors μ L R) (hl : Measurable len)
    (p : ∀ᵐ t ∂μ, 0 < len t) (exp : HasExpMoment (μ.map len)) :
    ∃ a : ℝ, 0 < a ∧ ltVal (-a) (μ.map len) ≠ ∞ ∧ ltVal (-a) (interiorLaw μ L R len) ≠ ∞ := by
  obtain ⟨a,ha,m⟩ := exp
  have := show IsFiniteMeasure (pairLaw μ L R len) by unfold pairLaw;infer_instance
  have f : ltVal (-a) (pairLaw μ L R len) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top m m) (pair_upper hl)
  obtain ⟨t,ht,b,e⟩ := small_tilt (pair_positive hl p) ha f
    (pair_mass hl c.left c.right c.pl c.pr)
  have q : ∀ᵐ x ∂μ.map len, 0 ≤ x :=
    (ae_map_iff hl.aemeasurable measurableSet_Ici).mpr (p.mono fun _ t => t.le)
  have y := ne_top_of_le_ne_top m (tilt_le q b.le)
  refine ⟨t,ht,y,?_⟩
  have eq : ltVal (-t) (interiorLaw μ L R len) = ∑' n, expense μ L R len (-t) n := by
    rw [interior_transform hl]
    apply tsum_congr
    intro n
    rw [expense,internalCost,lintegral_indicator (inside_meas c.left c.right n)]
  rw [eq]
  exact sum_two_step e (expense_finite hl y 0) (expense_finite hl y 1)
    (expense_step c.left c.right hl)

theorem segment_moment {F D : Measure ℝ} (a : Decoration μ L R len F D)
    (p : ∀ᵐ x ∂F, 0 < x) (exp : HasExpMoment F) :
    HasExpMoment (gaps μ L R len) := by
  rw [← a.total] at exp p
  rw [ae_map_iff a.measurable.aemeasurable measurableSet_Ioi] at p
  obtain ⟨t,ht,hm,y⟩ := interior_moment a.toColors a.measurable p exp
  have side (s : Set E) : ltVal (-t) ((μ.restrict s).map len) ≠ ∞ := by
    apply ne_top_of_le_ne_top hm
    rw [ltVal,ltVal,lintegral_map (test_meas _) a.measurable,
      lintegral_map (test_meas _) a.measurable]
    exact lintegral_mono' Measure.restrict_le_self le_rfl
  refine ⟨t,ht,?_⟩
  rw [factor_transform a.left a.right a.disjoint a.measurable]
  exact ENNReal.mul_ne_top y (ENNReal.mul_ne_top (side L) (side R))

end RenewalSymmetry.Hazard
