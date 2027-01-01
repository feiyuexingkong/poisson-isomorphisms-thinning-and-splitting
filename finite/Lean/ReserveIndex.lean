module

public import CriticalData

@[expose] public section

/-! # Choosing the first small Poisson atom as a column cutoff -/
open MeasureTheory Set Filter Function Real PoissonGroups
open scoped Topology
noncomputable section
namespace FinitePoissonSplitting
namespace Closing


variable {a b c : ℝ} {K R M i j : ℕ}

lemma mass_exp_lower (hi : (i:ℝ) ≤ exp c * a) :
    exp (-a - (i:ℝ)*c) ≤ mass a i := by
  have f : (i.factorial:ℝ) ≤ (i:ℝ)^i := by exact_mod_cast Nat.factorial_le_pow i
  have w : (i.factorial:ℝ) ≤ exp c ^ i * a^i :=
    f.trans (by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hi i)
  rw [exp_sub,exp_natCast_mul,mass,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [mul_le_mul_of_nonneg_left w (exp_pos (-a)).le]

lemma Band.mass_small_lower (h : Band a b K) {N : ℕ} (hi : i ≤ N) :
    exp (-2 - (N:ℝ)^2) ≤ mass b i := by
  have t : (i:ℝ) ≤ N := by exact_mod_cast hi
  have e : (i:ℝ) ≤ exp (N:ℝ) * b :=
    (t.trans (by linarith [add_one_le_exp (N:ℝ)] : (N:ℝ) ≤ exp (N:ℝ))).trans
      (le_mul_of_one_le_right (exp_pos _).le (by linarith [h.low]))
  refine (exp_le_exp.mpr ?_).trans (mass_exp_lower e)
  nlinarith [h.high,Nat.cast_nonneg (α := ℝ) N]

lemma Band.M_exists (h : Band a b K) (la : exp 4000000 ≤ a) :
    ∃ M : ℕ, 10000000 ≤ M ∧ (M:ℝ) ≤ a/10000 ∧
      exp (-(300*a)) ≤ mass b M ∧ mass b (M+1) < exp (-(300*a)) := by
  classical
  have w : ∃ j, mass b (j+1) < exp (-(300*a)) :=
    (((mass_tail_summable b 1).tendsto_atTop_zero).eventually
      (gt_mem_nhds (exp_pos _))).exists

  let m := Nat.find w
  have z : mass b (m+1) < exp (-(300*a)) := Nat.find_spec w
  have l : 10000000 ≤ m := by
    by_contra! n
    have y := h.mass_small_lower (show m+1 ≤ 10000000 by omega)
    norm_num at y
    have x := exp_lt_exp.mp (y.trans_lt z)
    linarith [h.large]
  have k : exp (-(300*a)) ≤ mass b m := by
    have d : ¬mass b (m-1+1) < exp (-(300*a)) :=
      Nat.find_min w (show m-1 < m by omega)
    rwa [show m-1+1=m by omega,not_lt] at d
  refine ⟨m,l,?_,k,z⟩
  have u := poisson_chernoff h.pb 4000000 (by norm_num) m
  have g : mass b m ≤ poissonTail b m := by
    rw [poissonTail_succ b m]
    exact le_add_of_nonneg_right (poissonTail_nonneg h.pb.le _)
  have f := exp_le_exp.mp (k.trans (g.trans u))
  linarith [mul_le_mul h.high la (exp_pos _).le (by norm_num),h.pb,h.pa]

lemma Band.reserve (h : Band a b K) (r : (R:ℝ) ≤ 41*a) (l : 10000000 ≤ M)
    (w : (M:ℝ) ≤ a/10000) (m : mass b (M+1) < exp (-(300*a))) :
    ReserveFits a b R M := by
  have p := h.pa
  have y : 42 ≤ exp 5 := by
    have g := pow_le_pow_left₀ (show (0:ℝ) ≤ 1/2+1 by norm_num) (add_one_le_exp (1/2)) 10
    rw [← exp_natCast_mul] at g
    norm_num at g
    linarith
  have base : mass b (M+1) ≤ mass b 0 * mass a (R+(M+1)) := by
    rw [mass_eq b 0,expTerm_zero,mul_one]
    have e : ((R+(M+1):ℕ):ℝ) ≤ exp 5 * a := by
      push_cast
      linarith [mul_le_mul_of_nonneg_right y p.le,h.large]
    refine m.le.trans (le_trans ?_ (mul_le_mul_of_nonneg_left
      (mass_exp_lower e) (exp_pos (-b)).le))
    rw [← exp_add,exp_le_exp]
    push_cast
    linarith [h.high,h.large]
  intro j hj
  induction j,hj using Nat.le_induction with
  | base => exact base
  | succ j hj ih =>
    have z : (10000000:ℝ) ≤ j := by exact_mod_cast (show 10000000 ≤ j by omega)
    have g : b*((R:ℝ)+j+1) ≤ a*((j:ℝ)+1) := by
      nlinarith [h.high,h.large, mul_le_mul_of_nonneg_left r h.pb.le,
        mul_le_mul_of_nonneg_left h.high (Nat.cast_nonneg (α := ℝ) R)]
    have e := mul_le_mul_of_nonneg_right g (mass_nonneg h.pb.le j)
    have f := mul_le_mul_of_nonneg_left ih p.le
    have s := mass_succ a (R+j)
    push_cast at s
    rw [← Nat.add_assoc]
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < (j:ℝ)+1)).mp
    rw [mass_succ]
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < (R:ℝ)+j+1)).mp
    linarith [mul_le_mul_of_nonneg_left f (show 0 ≤ (j:ℝ)+1 by positivity),
      congrArg (fun x => ((j:ℝ)+1)*mass b 0*x) s]

end Closing
end FinitePoissonSplitting
