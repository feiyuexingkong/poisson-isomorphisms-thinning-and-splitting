module

public import MatchProof
public import ReserveIndex

@[expose] public section

/-! # A large column is seen only very deep in the tail -/
open MeasureTheory Set Filter Function Real PoissonGroups
open scoped Topology
noncomputable section
namespace FinitePoissonSplitting
namespace Closing


variable {a b : ℝ} {K R M i j : ℕ}

lemma Band.get_data (h : Band a b K) (la : exp 4000000 ≤ a) :
    ∃ R M, TailData a b K R M := by
  obtain ⟨m,l,u,v,t⟩ := h.M_exists la
  let r := ⌈40*a⌉₊
  have p : (r:ℝ) ≤ 41*a := by
    have e : (r:ℝ) < 40*a+1 := Nat.ceil_lt_add_one (by linarith [h.pa])
    linarith [h.large]
  exact ⟨r,m,⟨h,Nat.le_ceil _,p,l,u,h.reserve p l u t,v⟩⟩

namespace TailData
variable (h : TailData a b K R M)
include h

lemma row_witness (hi : K < i) : 1/4 * mass a i ≤ rows a b K R M i := by
  have f : mass a i ≤ poissonTail a i := by
    rw [poissonTail_succ a i]
    exact le_add_of_nonneg_right (poissonTail_nonneg h.pa.le _)
  rcases le_or_gt i R with w|w
  · rw [row_mid hi w]
    have e : poissonTail b (M+1) ≤ poissonTail a (R+M+1) := by
      apply (mass_tail_summable b (M+1)).tsum_le_tsum _ (mass_tail_summable a (R+M+1))
      intro j
      have v : mass b 0 ≤ 1 := by rw [mass_eq,expTerm_zero]; linarith [h.zero_bounds.2]
      have q := h.fits (j+(M+1)) (by omega)
      rw [show R+(j+(M+1))=j+(R+M+1) by omega] at q
      exact q.trans (mul_le_of_le_one_left (mass_nonneg h.pa.le _) v)
    linarith [mass_nonneg h.pa.le i,poissonTail_succ a i,
      poissonTail_antitone h.pa.le (show i+1 ≤ R+M+1 by omega)]

  rw [h.row_tail w,mul_comm (poissonTail a i)]
  have u := poissonTail_succ b 0
  rw [poissonTail_zero,mass_eq,expTerm_zero] at u
  exact mul_le_mul (by linarith [h.zero_bounds.1,
    poissonTail_antitone h.pb.le (show 1 ≤ M+1 by omega)]) f
    (mass_nonneg h.pa.le _) (sub_nonneg.mpr (poissonTail_le_one h.pb.le _))

lemma positive_join (u : 0 < join (rows a b K R M) (totals a b K R M) i j) :
    K ≤ i ∧ rows a b K R M (i+1) < totals a b K R M (i+j) := by
  have f := h.couple.row i
  have lo : K ≤ i := by
    by_contra! e
    have q : join (rows a b K R M) (totals a b K R M) i j ≤
        rows a b K R M i - rows a b K R M (i+1) :=
      (f.summable.le_tsum j (fun _ _ => overlap_nonneg ..)).trans_eq f.tsum_eq
    rw [h.row_initial e.le,h.row_initial (show i+1 ≤ K by omega),sub_self] at q
    exact u.not_ge q
  exact ⟨lo,lt_of_not_ge fun e => u.ne' (overlap_zero e)⟩

lemma outside (u : 0 < join (rows a b K R M) (totals a b K R M) i j)
    (hj : 3 ≤ j) : 11/10*a < (i:ℝ)+2 := by
  obtain ⟨k,e⟩ := h.positive_join u
  by_contra! x
  have n : i+1 ≤ R := by
    have y : (i:ℝ)+1 ≤ R := by linarith [h.rlo,h.pa]
    exact_mod_cast y
  have d := delta_central_negative h.pa h.pb (show b ≤ 13/10 by linarith [h.high])
    (show cutoff a b < i+1 by rw [← h.cutoff_eq];omega)
    (by push_cast; linarith)
  have r := e.trans_le (h.total_mono (show i+1+2 ≤ i+j by omega))
  rw [row_mid (show K < i+1 by omega) n,total_mid (K := K) (R := R) (M := M)
    (n := i+1+2) (by omega) (by have := h.Mthree;omega)] at r
  unfold delta at d
  linarith

end TailData

end Closing
end FinitePoissonSplitting
