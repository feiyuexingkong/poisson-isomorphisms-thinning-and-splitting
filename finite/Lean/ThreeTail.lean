module

public import SmallMoves

@[expose] public section

/-!
# A shorter estimate for moving the tails near the diagonal

Three ratios followed by a geometric estimate suffice, uniformly down
to the first relevant tail n = 4. This also leaves a fixed margin for
nearby unequal intensities.
-/
open Real PoissonGroups
noncomputable section
namespace FinitePoissonSplitting

variable {c d : ℝ} {n : ℕ}

def tailFactor (x : ℝ) :=
  1 + x/(x+1) * (1 + x/(x+2) * (1 + x/(x+3) * (1 + x/4)))

theorem tailFactor_bound {x : ℝ} (hx : 4 ≤ x) :
    tailFactor x ≤ (99/100)*(x-1) := by
  obtain ⟨u,hu,rfl⟩ := exists_nonneg_add_of_le hx
  unfold tailFactor
  field_simp
  rw [← sub_nonneg]
  ring_nf
  positivity

theorem tail_geometric (hc : 0 ≤ c) (hn : c ≤ (n:ℝ)) :
    expTail c (n+3) ≤ (1+(n:ℝ)/4)*expTerm c (n+3) := by
  have h : ((n:ℝ)+4) * expTail c (n+4) ≤ c * expTail c (n+3) := by
    rw [expTail,expTail,← tsum_mul_left,← tsum_mul_left]
    refine (((summable_nat_add_iff (n+4)).mpr (expTerm_summable c)).mul_left
      ((n:ℝ)+4)).tsum_le_tsum ?_
      (((summable_nat_add_iff (n+3)).mpr (expTerm_summable c)).mul_left c)
    intro i
    rw [← expTerm_succ c (i+(n+3)), show i+(n+3)+1 = i+(n+4) by omega]
    exact mul_le_mul_of_nonneg_right (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) i])
      (expTerm_nonneg hc _)
  have q := h.trans (mul_le_mul_of_nonneg_right hn (expTail_nonneg hc (n+3)))
  linarith [expTail_step c (n+3),congrArg (fun x => (n:ℝ)*x) (expTail_step c (n+3))]

theorem tail_recur (hc : 0 ≤ c) (hn : c ≤ (n:ℝ)) {i : ℕ} {u : ℝ}
    (e : expTail c (i+1) ≤ u * expTerm c (i+1)) (hu : 0 ≤ u) :
    expTail c i ≤ (1 + n/((i:ℝ)+1) * u) * expTerm c i := by
  have h : expTerm c (i+1) ≤ (n/((i:ℝ)+1)) * expTerm c i := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm,expTerm_succ]
    exact mul_le_mul_of_nonneg_right hn (expTerm_nonneg hc _)
  rw [expTail_step c i]
  linarith [mul_le_mul_of_nonneg_left h hu]

theorem tail_three (hc : 0 ≤ c) (hn : c ≤ (n:ℝ)) :
    expTail c n ≤ tailFactor n * expTerm c n := by
  have a := tail_recur hc hn (i := n+2) (tail_geometric hc hn) (by positivity)
  have b := tail_recur hc hn (i := n+1) a (by positivity)
  have g := tail_recur hc hn (i := n) b (by positivity)
  push_cast at g
  rw [show (n:ℝ)+1+1 = n+2 by ring,show (n:ℝ)+2+1 = n+3 by ring] at g
  exact g

theorem charge_linear (hc : 3 ≤ c) (hn : c < (n:ℝ)) :
    charge c n ≤ ((99/100)*(n-1:ℝ)) * expTerm c n := by
  have q : 4 ≤ n := by
    have e : (3:ℝ) < n := by linarith
    have : 3 < n := by exact_mod_cast e
    omega
  rw [charge,ite_eq_left hn]
  exact (tail_three (by linarith : 0 ≤ c) hn.le).trans
    (mul_le_mul_of_nonneg_right (tailFactor_bound (by exact_mod_cast q))
      (expTerm_nonneg (by linarith) _))

theorem charge_four (hc : 3 ≤ c) : charge c 4 ≤ 3 * expTerm c 4 := by
  have p := expTerm_nonneg (show 0 ≤ c by linarith) 4
  by_cases h : c < ((4:ℕ):ℝ)
  · have s := charge_linear hc h
    norm_num at s
    linarith
  rw [charge_zero (le_of_not_gt h)]
  positivity

theorem charge_five (hc : 3 ≤ c) : charge c 5 ≤ (10/3) * expTerm c 5 := by
  have p := expTerm_nonneg (show 0 ≤ c by linarith) 5
  by_cases h : c < ((5:ℕ):ℝ)
  · rw [charge,ite_eq_left h]
    exact (tail_three (by linarith : 0 ≤ c) h.le).trans
      (mul_le_mul_of_nonneg_right (by norm_num [tailFactor]) p)
  rw [charge_zero (le_of_not_gt h)]
  positivity

structure ComparableRates (c d : ℝ) : Prop where
  lo : 3 ≤ c
  hi : 3 ≤ d
  c_le : c ≤ 1001/1000*d
  d_le : d ≤ 1001/1000*c

theorem ComparableRates.flip (h : ComparableRates c d) : ComparableRates d c :=
  ⟨h.hi,h.lo,h.d_le,h.c_le⟩

theorem ComparableRates.pos (h : ComparableRates c d) : 0 < c := by linarith [h.lo]

theorem ComparableRates.cover_one (h : ComparableRates c d) (i : ℕ) :
    charge c (i+2) ≤ expTerm c i * expTerm d 1 := by
  rw [expTerm_one]
  have p := expTerm_pos h.pos i
  by_cases m : c < ((i+2:ℕ):ℝ)
  · refine (charge_linear h.lo m).trans ?_
    push_cast at m ⊢
    have f := expTerm_succ c (i+1)
    push_cast at f
    rw [show (i:ℝ)+1+1 = i+2 by ring,show i+1+1 = i+2 by omega] at f
    have e : expTerm c (i+2) ≤ expTerm c (i+1) := by
      apply le_of_mul_le_mul_left _ h.pos
      rw [← f]
      exact mul_le_mul_of_nonneg_right m.le (expTerm_pos h.pos _).le
    have v := mul_le_mul_of_nonneg_left e (show 0 ≤ (i:ℝ)+1 by positivity)
    have z : 99/100*c ≤ d := by linarith [h.c_le,h.hi]
    linarith [mul_le_mul_of_nonneg_right z p.le,expTerm_succ c i]
  rw [charge_zero (le_of_not_gt m)]
  exact mul_nonneg p.le h.flip.pos.le

theorem ComparableRates.cover_two (h : ComparableRates c d) (i : ℕ) :
    charge c (i+1) ≤ expTerm c i * expTerm d 2 := by
  have p := expTerm_pos h.pos i
  by_cases m : c < ((i+1:ℕ):ℝ)
  · refine (charge_linear h.lo m).trans ?_
    push_cast
    have l : c ≤ expTerm d 2 := by
      norm_num [expTerm,Nat.factorial]
      nlinarith [h.c_le,h.hi]
    linarith [mul_le_mul_of_nonneg_right l p.le,expTerm_succ c i,
      mul_pos (show 0 < (i:ℝ)+1 by positivity) (expTerm_pos h.pos (i+1)),
      expTerm_pos h.pos (i+1)]
  rw [charge_zero (le_of_not_gt m)]
  exact mul_nonneg p.le (expTerm_pos h.flip.pos _).le

theorem ComparableRates.shift_nonneg (h : ComparableRates c d) (i j : ℕ) :
    0 ≤ expTerm c i * expTerm d j + shift c i j := by
  have ep := expTerm_pos h.pos i
  match j with
  | 0 =>
    by_cases hi : c < i
    · rw [expTerm_zero,mul_one,shift_axis hi,add_neg_cancel]
    rw [shift,charge_zero (le_of_not_gt hi),sub_zero,expTerm_zero,mul_one]
    exact add_nonneg ep.le (charge_nonneg h.pos.le _)
  | 1 =>
    rw [shift]
    linarith [charge_nonneg h.pos.le i,h.cover_one i]
  | 2 =>
    rw [shift]
    linarith [charge_nonneg h.pos.le (i+2),h.cover_two i]
  | j+3 =>
    rw [shift,add_zero]
    exact mul_nonneg ep.le (expTerm_pos h.flip.pos _).le

end FinitePoissonSplitting
