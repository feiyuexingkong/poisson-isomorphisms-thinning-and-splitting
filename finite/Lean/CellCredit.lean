module

public import TrialCost

@[expose] public section

/-! # Concentrating a complete column trial on row four -/
open MeasureTheory Set Filter Function Real PoissonGroups
open scoped Topology
noncomputable section
namespace FinitePoissonSplitting
namespace Closing


open Roles

variable {i j : ℕ} {p q r : ℕ → ℝ} {t : Table}

def rightCredit (p : ℕ → ℝ) (t : Table) (i j : ℕ) :=
  if i = 4 then need (p j) (t 0 j) else 0

lemma need_nonneg (x y : ℝ) : 0 ≤ need x y := by
  unfold need
  split
  · next e => exact sub_nonneg.mpr e.2.le
  exact le_rfl

lemma right_credits (p : ℕ → ℝ) (t : Table) :
    Credits p (colEnd t) (fun j i => rightCredit p t i j) := by
  constructor
  · intro i j
    rw [rightCredit]
    split
    · exact need_nonneg _ _
    exact le_rfl
  · intro j; rfl
  · intro j
    simpa [rightCredit,eq_comm,colEnd] using hasSum_ite_eq (4:ℕ) (need (p j) (t 0 j))

lemma fee_min (hi : 0 < i) {x y : ℝ} (hp : 0 < x) :
    need x y / chance (y/x) i ≤ x := by
  by_cases e : 0 < y ∧ y < x
  · have u := div_pos e.1 hp
    have v := (div_lt_one hp).mpr e.2
    have w : (y/x)^rounds i ≤ y/x := by
      simpa using pow_le_pow_of_le_one u.le v.le (show 1 ≤ rounds i by unfold rounds;omega)
    rw [need,ite_eq_left e,div_le_iff₀ (chance_positive hi),chance,ite_eq_left ⟨u,v⟩]
    linarith [(le_div_iff₀ hp).mp w]
  rw [need,ite_eq_right e,zero_div]
  exact hp.le

def offset (K : ℕ) (c : ℝ) (i j : ℕ) :=
  (if i = K ∧ j = 2 then c else 0) - (if i = K+1 ∧ j = 1 then c else 0)

lemma offset_diag (K : ℕ) (c : ℝ) (n : ℕ) : diag (offset K c) n = 0 := by
  rw [diag]
  simp only [offset,Finset.sum_sub_distrib,ite_and,Finset.sum_ite_eq',Finset.mem_range]
  split_ifs <;> first | exact sub_self _ | omega

lemma prop_fits (h : TableLaw p q r t) (pay : Covered p q (rowEnd t)) (i j : ℕ) :
    proportional p q t i j ≤ t i j := by
  unfold proportional
  split
  · exact h.nonneg _ _
  apply mul_le_of_le_one_left (h.nonneg _ _)
  unfold fraction need
  split
  · next l =>
    rw [div_le_one (sub_pos.mpr (h.partial_den pay i l))]
    linarith [pay i (Nat.pos_of_ne_zero (fun e => by subst i;exact l.2.ne h.p0)) l.1 l.2]
  · simp

lemma make_plan (h : TableLaw p q r t) (pay : Covered p q (rowEnd t)) {K : ℕ} {c : ℝ}
    (hk : 5 ≤ K)
    (feeBound : ∀ i j, 0 < i → 0 < j →
      costs p t (proportional p q t) (rightCredit p t) i j ≤ t i j + offset K c i j) :
    Plan p q r t (proportional p q t) (rightCredit p t) := by
  let f := proportional p q t
  let g := rightCredit p t
  have u := h.proportional_credits pay
  have v := right_credits p t
  refine ⟨h,u,v,?_,?_⟩
  · intro i j hi hj
    by_cases w : i = 4
    · have z := feeBound i j hi hj
      rw [offset,ite_eq_right (show ¬ (i=K ∧ j=2) by omega),
        ite_eq_right (show ¬ (i=K+1 ∧ j=1) by omega),sub_zero,add_zero] at z
      exact (add_le_add (h.increased u i j) (h.swap.increased v j i)).trans z
    rw [rightCredit,ite_eq_right w,add_zero]
    exact prop_fits h pay i j

  · intro n hn
    have e (i j : ℕ) : costs p t f g i j ≤ cut t i j + offset K c i j := by
      rcases eq_or_ne i 0 with x|x
      · subst i
        change fee p (rowEnd t) f 0 j + fee p (colEnd t) (fun a b => g b a) j 0 ≤ _
        rw [TableLaw.fee_zero _ _ (h.no_empty u j),TableLaw.fee_zero _ _ (f := fun a b => g b a) (i := j) (j := 0) (v.axis j)]
        simp [cut,offset,show 0 ≠ K by omega]
      rcases eq_or_ne j 0 with y|y
      · subst j
        change fee p (rowEnd t) f i 0 + fee p (colEnd t) (fun a b => g b a) 0 i ≤ _
        rw [TableLaw.fee_zero _ _ (u.axis i),TableLaw.fee_zero _ _ (f := fun a b => g b a) (i := 0) (j := i) (h.swap.no_empty v i)]
        simp [cut,offset]
      have p' := Nat.pos_of_ne_zero x
      have q' := Nat.pos_of_ne_zero y
      rw [cut,ite_eq_left ⟨p',q'⟩]
      exact feeBound i j p' q'
    have d : diag (costs p t f g) n ≤ diag (fun i j => cut t i j + offset K c i j) n :=
      Finset.sum_le_sum fun _ _ => e _ _
    rw [diag_add,offset_diag,add_zero] at d
    rw [← h.diagonal,split_diag t (by omega),add_sub_cancel_left]
    exact d

end Closing
end FinitePoissonSplitting
