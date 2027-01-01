module

public import BoundaryAtoms
public import InteriorY

@[expose] public section

/-! # The two remaining rows at the upper boundary -/
open MeasureTheory Set Filter Function Real PoissonGroups
open scoped Topology
noncomputable section
namespace FinitePoissonSplitting
namespace Closing


variable {a b e : ℝ} {K R M i : ℕ}

namespace Ready
variable (h : Ready a b K R M)
include h

lemma control_top (e : ℝ) (hi : i+1 = K) :
    99/100*mass a i ≤ control a b K R M e i ∧
    control a b K R M e i ≤ 101/100 * mass a i := by
  rw [final_control e hi]
  obtain ⟨p,q⟩ := h.last_q (i := i) (by omega) (by omega)
  obtain ⟨f,g⟩ := h.last_p (i := K) (by omega) (by omega)
  rw [hi] at p q
  constructor <;> linarith [mass_nonneg h.pa.le K]

lemma control_penultimate (e : ℝ) (hi : i+2 = K) :
    27/100 * mass a i ≤ control a b K R M e i ∧
    control a b K R M e i ≤ 31/100 * mass a i := by
  obtain ⟨p,q⟩ := h.last_q (i := i) (by omega) (by omega)
  obtain ⟨f,g⟩ := h.last_flow (i := i+1) (by omega) (by omega)
  obtain ⟨u,v⟩ := h.control_top e (i := i+1) (by omega)
  rw [final_control e (show i+1+1=K by omega)] at u v
  rw [control,ite_eq_right (by omega),ite_eq_left hi,show i+3=K+1 by omega]
  constructor <;> linarith [mass_nonneg h.pa.le i]

lemma control_previous (he : |e| ≤ 8/1000) (hi : i+2 = K) :
    53/100 * mass a i ≤ lag (control a b K R M e) i ∧
    lag (control a b K R M e) i ≤ 56/100 * mass a i := by
  have w := h.Klo
  cases i with
  | zero => omega
  | succ i =>
    rw [lag,control,ite_eq_left (show i+2 < K by omega)]
    obtain ⟨p,q⟩ := h.last_q (i := i) (by omega) (by omega)
    obtain ⟨f,g⟩ := h.last_provisional (i := i) (by omega) (by omega)
    have l : 535/1000 ≤ provisional a b K R M i + e := by linarith [(abs_le.mp he).1]
    have u : provisional a b K R M i + e ≤ 554/1000 := by linarith [(abs_le.mp he).2]
    constructor <;> linarith [mass_nonneg h.pa.le i,
      mul_le_mul_of_nonneg_right l (mass_nonneg h.pa.le i),
      mul_le_mul_of_nonneg_right u (mass_nonneg h.pa.le i)]

lemma third_penultimate (he : |e| ≤ 8/1000) (hi : i+2 = K) :
    4/10 * mass a i ≤ lowerZ a b K R M e i ∧
    lowerZ a b K R M e i ≤ 5/10 * mass a i := by
  obtain ⟨p,q⟩ := h.control_previous he hi
  obtain ⟨f,g⟩ := h.control_penultimate e hi
  obtain ⟨u,v⟩ := h.last_flow (i := i) (by omega) (by omega)
  rw [lowerZ_split e (show i < K by omega),gap,h.across_off (by omega)]
  constructor <;> linarith [mass_nonneg h.pa.le i]

lemma final_second (he : |e| ≤ 8/1000) (hi : i+1 = K) :
    4/10 * mass a i ≤ lowerY a b K R M e i ∧
    lowerY a b K R M e i ≤ 7/10 * mass a i := by
  obtain ⟨p,q⟩ := h.control_top e hi
  have u := lowerY_split (a := a) (b := b) (R := R) (M := M) e (show i < K by omega)
  have k := h.Klo
  cases i with
  | zero => omega
  | succ i =>
    rw [lag] at u
    obtain ⟨f,g⟩ := h.third_penultimate he (i := i) (by omega)
    obtain ⟨y,z⟩ := h.last_q (i := i) (by omega) (by omega)
    constructor <;> linarith [mass_nonneg h.pa.le i]

lemma lowerY_bound (he : |e| ≤ 8/1000) (hi : i < K) :
    3/100 * mass a i ≤ lowerY a b K R M e i := by
  rcases lt_trichotomy (i+2) K with u|u|u
  · exact h.interior_Y he u
  · have q := lowerY_split (a := a) (b := b) (R := R) (M := M) e hi
    linarith [(h.control_penultimate e u).1,(h.lag_bound he u.le).2,mass_nonneg h.pa.le i]
  · linarith [(h.final_second he (i := i) (by omega)).1,mass_nonneg h.pa.le i]

lemma lowerEnd_pos (he : |e| ≤ 8/1000) (i : ℕ) :
    0 ≤ lowerEnd a b K R M e i := by
  by_cases s : i < K
  · rcases lt_trichotomy (i+2) K with u|u|u
    · exact h.interior_end he u
    · have q := lowerY_split (a := a) (b := b) (R := R) (M := M) e s
      rw [lowerEnd,ite_eq_left s,h.line_off (by omega)]
      linarith [(h.control_penultimate e u).2,(h.lag_bound he u.le).1,
        (h.third_penultimate he u).2,mass_nonneg h.pa.le i]
    · rw [lowerEnd,ite_eq_left s,h.line_off (by omega),h.lowerZ_last e (by omega)]
      linarith [(h.final_second he (i := i) (by omega)).2,mass_nonneg h.pa.le i]
  rw [lowerEnd_off _ _ _ _ _ (not_lt.mp s)]

end Ready

end Closing
end FinitePoissonSplitting
