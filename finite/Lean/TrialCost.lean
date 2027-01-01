module

public import TrialJoint

@[expose] public section

/-! # The cellwise sufficient criterion -/
open MeasureTheory Set Filter Function IIDCloud PoissonGroups EquivariantThinning.Cube
open UniversalPoisson.Codes
noncomputable section
namespace FinitePoissonSplitting
namespace Roles


variable {i j n : ℕ} {p q r : ℕ → ℝ} {t : Table}

def fraction (p q u : ℝ) := need p u / (q-u)
def price (i : ℕ) (p q u : ℝ) := fraction p q u / chance (u/p) i

def proportional (p q : ℕ → ℝ) (t : Table) (i j : ℕ) :=
  if j = 0 then 0 else fraction (p i) (q i) (t i 0) * t i j

def Covered (p q u : ℕ → ℝ) :=
  ∀ i, 0 < i → 0 < u i → u i < p i → p i ≤ q i

def Budget (p q r : ℕ → ℝ) (t : Table) :=
  ∀ i j, 0 < i → 0 < j → 0 < t i j →
    price i (p i) (q i) (t i 0) + price j (p j) (r j) (t 0 j) ≤ 1

lemma price_formula {p q u : ℝ} (h : 0 < u) (hu : u < p) (i : ℕ) :
    price i p q u = (p-u)/((q-u)*(1-(u/p)^rounds i)) := by
  have hp := h.trans hu
  rw [price,fraction,need,ite_eq_left ⟨h,hu⟩,chance,
    ite_eq_left ⟨div_pos h hp,(div_lt_one hp).mpr hu⟩]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

lemma price_bound {p q u : ℝ} (hi : 0 < i) (h : 0 < u) (hu : u < p) (hq : p ≤ q) :
    price i p q u ≤ p/(q-u) := by
  have hp := h.trans hu
  have t := hu.trans_le hq
  have e : (u/p)^rounds i ≤ u/p := by
    have hn : 1 ≤ rounds i := by unfold rounds; omega
    simpa using pow_le_pow_of_le_one (div_pos h hp).le ((div_lt_one hp).mpr hu).le hn
  have d : 0 < 1-(u/p)^rounds i := sub_pos.mpr (e.trans_lt ((div_lt_one hp).mpr hu))
  rw [price_formula h hu,le_div_iff₀ (sub_pos.mpr t)]
  field_simp
  nlinarith [(le_div_iff₀ hp).mp e]

namespace TableLaw
variable (H : TableLaw p q r t)
include H

lemma partial_den (h : Covered p q (rowEnd t)) (i : ℕ)
    (h0 : 0 < t i 0 ∧ t i 0 < p i) : t i 0 < q i :=
  h0.2.trans_le (h i (Nat.pos_of_ne_zero (fun e => by subst i; exact h0.2.ne H.p0))
    h0.1 h0.2)

lemma proportional_credits (h : Covered p q (rowEnd t)) :
    Credits p (rowEnd t) (proportional p q t) := by
  constructor
  · intro i j
    unfold proportional
    split
    · exact le_rfl
    apply mul_nonneg _ (H.nonneg _ _)
    unfold fraction need
    split
    · next e =>
      exact div_nonneg (sub_nonneg.mpr e.2.le) (sub_nonneg.mpr (H.partial_den h i e).le)
    · simp
  · intro i; simp [proportional]
  · intro i
    have e := ((H.row i).sub (Upper.single_sum 0 (t i 0))).mul_left
      (fraction (p i) (q i) (t i 0))
    have s : fraction (p i) (q i) (t i 0) * (q i - t i 0) = need (p i) (rowEnd t i) := by
      unfold rowEnd fraction
      by_cases he : 0 < t i 0 ∧ t i 0 < p i
      · exact div_mul_cancel₀ _ (sub_pos.mpr (H.partial_den h i he)).ne'
      · simp [need,he]
    rw [s] at e
    refine e.congr_fun fun j => ?_
    by_cases z : j = 0 <;> simp [proportional,z]

omit H in
lemma proportional_fee (hj : 0 < j) :
    fee p (rowEnd t) (proportional p q t) i j = price i (p i) (q i) (t i 0) * t i j := by
  simp only [fee,proportional,price,rowEnd,ite_eq_right hj.ne']
  ring

lemma from_budget (l : Covered p q (rowEnd t)) (h : Covered p r (colEnd t))
    (b : Budget p q r t) :
    Plan p q r t (proportional p q t) (fun i j => proportional p r (fun i j => t j i) j i) := by
  let f := proportional p q t
  let g := proportional p r (fun i j => t j i)
  have hf := H.proportional_credits l
  have hg := H.swap.proportional_credits h
  have paid (i j) : costs p t f (fun i j => g j i) i j ≤ cut t i j := by
    by_cases hi : 0 < i
    · by_cases hj : 0 < j
      · have a := proportional_fee (p := p) (q := q) (t := t) (i := i) hj
        have d := proportional_fee (p := p) (q := r) (t := fun i j => t j i) (i := j) hi
        change fee p (rowEnd t) (proportional p q t) i j +
          fee p (rowEnd (fun a b => t b a)) (proportional p r (fun a b => t b a)) j i ≤ _
        rw [a,d,← add_mul,cut,ite_eq_left ⟨hi,hj⟩]
        rcases (H.nonneg i j).eq_or_lt with z|z
        · rw [← z,mul_zero]
        · exact mul_le_of_le_one_left z.le (b i j hi hj z)
      · have e : j = 0 := by omega
        subst j
        change fee p (rowEnd t) _ _ _ + fee p (colEnd t) g 0 i ≤ _
        rw [fee_zero _ _ (hf.axis i),fee_zero _ _ (H.swap.no_empty hg i)]
        simp [cut]
    · have e : i = 0 := by omega
      subst i
      change fee p (rowEnd t) f 0 j + fee p (colEnd t) g j 0 ≤ _
      rw [fee_zero _ _ (H.no_empty hf j),fee_zero _ _ (hg.axis j)]
      simp [cut]
  refine ⟨H,hf,hg,?_,?_⟩
  · intro i j hi hj
    have w := paid i j
    rw [cut,ite_eq_left ⟨hi,hj⟩] at w
    exact (add_le_add (H.increased hf i j) (H.swap.increased hg j i)).trans w
  · intro n hn
    rw [← H.diagonal,split_diag t (by omega),add_sub_cancel_left]
    exact Finset.sum_le_sum fun _ _ => paid _ _

end TableLaw

theorem realization {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] (ν : Measure S)
    [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (H : TableLaw p q r t) (l : Covered p q (rowEnd t)) (h : Covered p r (colEnd t))
    (b : Budget p q r t) : ∃ F G, Realizes ν p q r t F G :=
  trial ν (H.from_budget l h b)

end Roles
end FinitePoissonSplitting
