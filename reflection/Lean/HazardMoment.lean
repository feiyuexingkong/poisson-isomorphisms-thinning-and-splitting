module

public import HazardFirst
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

@[expose] public section

/-!
# Exponential moments and unbounded support of the first success law
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace RenewalSymmetry.Hazard

def HasExpMoment (J : Measure ℝ) : Prop :=
  ∃ a : ℝ, 0 < a ∧ ltVal (-a) J ≠ ∞

variable {J A B : Measure ℝ} {a b : ℝ}

lemma tilt_le (p : ∀ᵐ t ∂J, 0 ≤ t) (u : b ≤ a) :
    ltVal (-b) J ≤ ltVal (-a) J := by
  apply lintegral_mono_ae
  filter_upwards [p] with x hx
  simp only [test,neg_neg]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right u hx))

lemma tilt_zero [IsFiniteMeasure J] (p : ∀ᵐ t ∂J, 0 ≤ t) (ha : 0 < a)
    (finite : ltVal (-a) J ≠ ∞) :
    Tendsto (fun t => ltVal (-t) J) (𝓝 (0 : ℝ)) (𝓝 (J univ)) := by
  have v : (∫⁻ x, test (-0) x ∂J) = J univ := by simp [test]
  rw [← v]
  refine tendsto_lintegral_filter_of_dominated_convergence (test (-a))
    (F := fun t => test (-t)) (Eventually.of_forall fun _ => test_meas _) ?_ finite ?_
  · filter_upwards [gt_mem_nhds ha] with t ht
    filter_upwards [p] with x hx
    simp only [test,neg_neg]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht.le hx))
  · refine Eventually.of_forall fun x => ?_
    exact (show Continuous (fun t : ℝ => test (-t) x) by
      exact ENNReal.continuous_ofReal.comp (show Continuous (fun t : ℝ => Real.exp (- -t*x)) by fun_prop)).tendsto 0

lemma small_tilt [IsFiniteMeasure J] (p : ∀ᵐ t ∂J, 0 ≤ t) (ha : 0 < a)
    (finite : ltVal (-a) J ≠ ∞) (small : J univ < 1) :
    ∃ t : ℝ, 0 < t ∧ t < a ∧ ltVal (-t) J < 1 := by
  have h := (tilt_zero p ha finite).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have v : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t ∧ t < a ∧ ltVal (-t) J < 1 := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ha),
      h.eventually (gt_mem_nhds small)] with t ht u v
    exact ⟨ht,u,v⟩
  exact v.exists

theorem first_moment [IsProbabilityMeasure (A+B)] (p : ∀ᵐ t ∂(A+B), 0 < t)
    (h : HasExpMoment (A+B)) (ne : A ≠ 0) : HasExpMoment (firstLaw A B) := by
  obtain ⟨a,ha,m⟩ := h
  have ale : A ≤ A+B := Measure.le_add_right le_rfl
  have ble : B ≤ A+B := Measure.le_add_left le_rfl
  have := isFiniteMeasure_of_le (A+B) ale
  have := isFiniteMeasure_of_le (A+B) ble
  have pm : ∀ᵐ t ∂(A+B), 0 ≤ t := p.mono fun _ ht => ht.le
  have small : B univ < 1 := by
    have hA := mt Measure.measure_univ_eq_zero.mp ne
    calc
      _ < A univ + B univ := ENNReal.lt_add_right (measure_ne_top _ _) hA |>.trans_eq (add_comm _ _)
      _ = 1 := by rw [← add_apply,measure_univ]
  have ub : ltVal (-a) B ≤ ltVal (-a) (A+B) := lintegral_mono' ble le_rfl
  obtain ⟨t,ht,u,bt⟩ := small_tilt (ae_mono ble pm) ha (ne_top_of_le_ne_top m ub) small
  have ua : ltVal (-t) A ≤ ltVal (-a) (A+B) :=
    (tilt_le (ae_mono ale pm) u.le).trans (lintegral_mono' ale le_rfl)
  have rb : (ltVal (-t) B).toReal < 1 := by
    simpa using (ENNReal.toReal_lt_toReal (ne_top_of_lt bt) ENNReal.one_ne_top).mpr bt
  refine ⟨t,ht,?_⟩
  rw [(law_values ENNReal.toReal_nonneg ENNReal.toReal_nonneg rb
    (ENNReal.ofReal_toReal (ne_top_of_le_ne_top m ua)).symm
    (ENNReal.ofReal_toReal (ne_top_of_lt bt)).symm).1]
  exact ENNReal.ofReal_ne_top

lemma nonempty_tail (p : ∀ᵐ t ∂J, 0 < t) (ne : J ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ J (Ioi δ) ≠ 0 := by
  by_contra! h
  have zero : J (Ioi 0) = 0 := by
    have cover : Ioi (0:ℝ) ⊆ ⋃ n : ℕ, Ioi (1/((n:ℝ)+1)) := by
      intro x hx
      obtain ⟨n,hn⟩ := exists_nat_gt (1/x)
      apply mem_iUnion.mpr
      refine ⟨n,?_⟩
      rw [mem_Ioi,div_lt_iff₀ (by positivity : (0:ℝ)<n+1),mul_comm]
      exact (div_lt_iff₀ (mem_Ioi.mp hx)).mp (by linarith)
    exact measure_mono_null cover (measure_iUnion_null fun _ => h _ (by positivity))
  have full : J (Ioi 0) = J univ :=
    measure_congr (p.mono fun t ht => ⟨fun _ => mem_univ t,fun _ => ht⟩)
  exact ne (Measure.measure_univ_eq_zero.mp (full.symm.trans zero))

theorem first_unbounded [SFinite B] (pa : ∀ᵐ t ∂A, 0 < t) (pb : ∀ᵐ t ∂B, 0 < t)
    (na : A ≠ 0) (nb : B ≠ 0) (x : ℝ) :
    0 < firstLaw A B (Ioi x) := by
  obtain ⟨δ,hδ,w⟩ := nonempty_tail pb nb
  have y (n : ℕ) : 0 < terms A B n (Ioi (n * δ)) := by
    induction n with
    | zero =>
      obtain ⟨s,hs,k⟩ := nonempty_tail pa na
      simp only [terms,Nat.cast_zero,zero_mul]
      exact (pos_iff_ne_zero.mpr k).trans_le (measure_mono (Ioi_subset_Ioi hs.le))
    | succ n ih =>
      rw [terms,Measure.conv,Measure.map_apply (by fun_prop) measurableSet_Ioi]
      have sub : Ioi ((n:ℝ)*δ) ×ˢ Ioi δ ⊆
          (fun v : ℝ × ℝ => v.1 + v.2) ⁻¹' Ioi (((n+1:ℕ):ℝ)*δ) := by
        intro v hv
        change ((n+1:ℕ):ℝ)*δ < v.1 + v.2
        rw [Nat.cast_succ,add_mul,one_mul]
        exact add_lt_add hv.1 hv.2
      apply lt_of_lt_of_le _ (measure_mono sub)
      rw [Measure.prod_prod]
      exact pos_iff_ne_zero.mpr (mul_ne_zero ih.ne' w)
  obtain ⟨n,hn⟩ := exists_nat_gt (x/δ)
  exact ((y n).trans_le (measure_mono
    (Ioi_subset_Ioi ((div_lt_iff₀ hδ).mp hn).le))).trans_le (Measure.le_sum (terms A B) n _)

end RenewalSymmetry.Hazard
