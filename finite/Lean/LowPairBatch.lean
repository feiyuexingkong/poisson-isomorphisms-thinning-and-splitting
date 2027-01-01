module

public import LowPair

@[expose] public section

/-! # Purifying the mixed-pair test while retaining its support -/
open MeasureTheory Set Filter Function IIDCloud PoissonGroups EquivariantThinning.Cube
noncomputable section
namespace FinitePoissonSplitting
namespace Minimum
open Trial

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} {a b t : ℝ}
  {n : ℕ}

omit [MeasurableSpace S] in
lemma permutation_sum (π : Perm n) (f : Tuple S n → ℝ) (z : Tuple S n) :
    (∑ σ : Perm n, f (perm π (perm σ z))) = ∑ σ : Perm n, f (perm σ z) :=
  Equiv.sum_comp (Equiv.mulRight π) (fun σ : Perm n => f (perm σ z))

namespace Region

variable (M : Region ν (x a b))

def oneWeight (z : Tuple S 2) := 2*p a b*rho a b * (M.blue 0 z * M.red 1 z)
def twoWeight (z : Tuple S 2) := p a b * (1-rho a b * M.mix 0 1 z)

def pairWeight (k : Slot 2) (z : Tuple S 2) :=
  if k = 2 then M.twoWeight z else if k = 1 then M.oneWeight z else 0

lemma pair_total (z : Tuple S 2) :
    (∑ k, ∑ π : Perm 2, M.pairWeight k (perm π z)) = num 2 * p a b := by
  have u (v : Tuple S 2) :
      M.oneWeight v + M.oneWeight (perm (Equiv.swap 0 1) v) +
        2*M.twoWeight v = 2*p a b := by
    change M.oneWeight v + 2*p a b*rho a b*(M.blue 1 v * M.red 0 v) +
      2*M.twoWeight v = _
    rw [oneWeight,twoWeight,mix]
    ring
  have w := Finset.sum_congr (s₁ := (Finset.univ : Finset (Perm 2))) rfl
    (fun π _ => u (perm π z))
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,permutation_sum,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at w
  rw [Fin.sum_univ_three]
  norm_num [pairWeight,num]
  linarith

def pairBatch (s : Band a b t) : Batch S 2 (p a b) where
  w := M.pairWeight
  meas k := by
    by_cases h : k = 2
    · subst k
      exact measurable_const.mul (measurable_const.sub (measurable_const.mul (M.mix_meas 0 1)))
    by_cases l : k = 1
    · subst k
      exact measurable_const.mul ((M.blue_meas 0).mul (M.red_meas 1))
    rw [show M.pairWeight k = (fun _ => 0) by funext z; simp [pairWeight,h,l]]
    exact measurable_const
  nonneg k z := by
    unfold pairWeight
    split
    · have v := M.mix_bounds 0 1 z
      exact mul_nonneg s.pp.le (sub_nonneg.mpr
        ((mul_le_mul s.rho_le v.2 v.1 zero_le_one).trans (by norm_num)))
    split
    · exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) s.pp.le) s.rho_lo.le)
        (mul_nonneg (M.blue_bounds _ _).1 (M.red_bounds _ _).1)
    · exact le_rfl
  total := M.pair_total
  pos := s.pp

variable {M} {D : Decision ν ∅ 2 (Slot 2)}

def SupportedPair (M : Region ν (x a b)) (D : Decision ν ∅ 2 (Slot 2)) :=
  ∀ k π z, z ∈ D.D k π → 0 < M.pairWeight k (perm π z)

lemma pair_compl (h : M.SupportedPair D) :
    ∀ᵐ z ∂iid ν 2, hit (D.event 2) z = 1 - hit (D.event 1) z := by
  refine event_complement (by decide) ?_
  intro k π z hz
  by_contra! e
  have v := h _ _ _ hz
  simp [pairWeight,e.1,e.2] at v

lemma pair_mixed (h : M.SupportedPair D) (z : Tuple S 2) (hz : z ∈ D.event 1) :
    M.mix 0 1 z = 1 := by
  obtain ⟨π,hπ⟩ := hz
  have w : 0 < M.oneWeight (perm π z) := h _ _ _ hπ
  rw [← M.mix_perm π z]
  rw [oneWeight,blue] at w
  rw [mix,blue,blue]
  rcases M.red_values 0 (perm π z) with a|a <;>
    rcases M.red_values 1 (perm π z) with b|b <;> norm_num [a,b] at w
  norm_num [a,b]

variable [IsProbabilityMeasure ν]

def contact {s : Band a b t} (h : M.SupportedPair D) (R : Implements (M.pairBatch s) D) :
    Contact M (rho a b) where
  E := D.event 1
  meas := D.event_meas _
  symm := D.event_labels _
  mixed := pair_mixed h
  lo := s.rho_lo.le
  hi := s.rho_le
  law f hf := by
    have v := R.invariant_weight 2 M.twoWeight
      (fun π z => by change M.twoWeight (perm π z) = _; rw [twoWeight,M.mix_perm]; rfl) f hf
    have i := EquivariantThinning.Boxes.int_bdd (μ := iid ν 2) hf.1 hf.2.1
    have j := integral_bdd_mul (μ := iid ν 2) (hit_meas (D.event_meas 1)) (hit_norm _) hf.1 hf.2.1
    have u := integral_bdd_mul (μ := iid ν 2) (M.mix_meas 0 1) (M.mix_norm _ _) hf.1 hf.2.1
    have t : (∫ z, hit (D.event 2) z * f z ∂iid ν 2) =
        (∫ z, f z ∂iid ν 2) - (∫ z, hit (D.event 1) z * f z ∂iid ν 2) := by
      rw [← integral_sub i j]
      apply integral_congr_ae
      filter_upwards [pair_compl h] with z hz
      rw [hz,sub_mul,one_mul]
    simp only [twoWeight,mul_assoc,sub_mul,one_mul] at v
    rw [t,integral_const_mul,integral_sub i (u.const_mul _),integral_const_mul] at v
    linarith [mul_left_cancel₀ s.pp.ne' v]

end Region
end Minimum
end FinitePoissonSplitting
