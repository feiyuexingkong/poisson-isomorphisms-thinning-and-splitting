module

public import LateSupply

@[expose] public section

/-!
# Simultaneous singleton allocation on pure and mixed rows
-/
open MeasureTheory Set Filter IIDCloud
open scoped Classical
noncomputable section
namespace EquivariantThinning.Tori.Late.Cycle
open Cube EquivariantThinning.Ordering Repair

variable {p n : ℕ} [Fact p.Prime] {S : Type*} [MeasurableSpace S]
open Family Counts TV CircleRows
namespace Density
variable (D : Density)

lemma scale_fill {x y : ℝ} (l : 0 ≤ x) (u : x ≤ y) :
    ∃ t ∈ Icc (0:ℝ) 1, t * y = x := by
  rcases l.eq_or_lt with e|h
  · exact ⟨0,⟨le_rfl,zero_le_one⟩,(zero_mul _).trans e⟩
  have k := h.trans_le u
  exact ⟨x/y,⟨div_nonneg l k.le,(div_le_one k).mpr u⟩,div_mul_cancel₀ _ k.ne'⟩

structure Allocation (R P M s : ℝ) where
  usePure : Bool
  x : ℝ
  y : ℝ
  unitX : x ∈ Icc (0:ℝ) 1
  unitY : y ∈ Icc (0:ℝ) 1
  circles : (if usePure then P else 0) + x*M = D.a * s
  torus : y * (R - P - x*M) = D.c * s

lemma assign {s R P M : ℝ} (l : 0 ≤ s) (u : s ≤ R) (q : 0 ≤ P)
    (r : 2*P ≤ D.a*R) (v : D.a * R ≤ M) : Nonempty (D.Allocation R P M s) := by
  have b := mul_le_mul_of_nonneg_left u D.lo.le
  have c := mul_nonneg D.c_pos.le l
  have a := mul_nonneg D.lo.le l
  by_cases t : P ≤ D.a*s
  · obtain ⟨x,hx,g⟩ := scale_fill (sub_nonneg.mpr t) (show D.a*s-P ≤ M by linarith only [v,b,q])
    have e : D.c * s ≤ R - P - x*M := by unfold Density.c; linarith only [u,g]
    obtain ⟨y,hy,j⟩ := scale_fill c e
    exact ⟨true,x,y,hx,hy,by simp only [ite_true,g]; ring,j⟩
  obtain ⟨x,hx,g⟩ := scale_fill a (b.trans v)
  have e : D.c * s ≤ R - P - x*M := by
    have f : 2*s ≤ R := le_of_mul_le_mul_left (by linarith only [r,not_le.mp t]) D.lo
    have w := mul_le_of_le_one_left (l.trans u) D.hi.le
    unfold Density.c
    linarith only [r,w,f,g]
  obtain ⟨y,hy,j⟩ := scale_fill c e
  exact ⟨false,x,y,hx,hy,by simp [g],j⟩

variable {a b P : ℝ} {η : Bool}

lemma residual_bounds (d : D.a ≤ 1/4) (w : Window a b)
    (q : 0 ≤ P) (f : P + D.r p * pois a p ≤ D.a^2 * many a) :
    2*P ≤ D.a * D.leftOver p a b η ∧ D.leftOver p a b η ≤ many a := by
  have r := mul_nonneg (D.r_pos p).le ((pois_law w.pos.le).nonneg p)
  have h := many_nonneg w.pos.le
  have e : D.reserveMass p b η ≤ (many a)^2 := by
    refine le_trans ?_ w.target_tail
    exact sub_le_self _ (ite_nonneg (mul_nonneg (D.r_pos p).le ((pois_law w.lo).nonneg _)) le_rfl)
  have u : many a ≤ 2 * D.leftOver p a b η := by
    have t : D.a^2 ≤ 1/16 := by nlinarith only [D.lo,d]
    unfold leftOver
    linarith only [f,e,mul_le_mul_of_nonneg_right t h,mul_le_mul_of_nonneg_left w.source_tail h,q,h]
  constructor
  · linarith only [f,mul_le_mul_of_nonneg_right d (mul_nonneg D.lo.le h),
      mul_le_mul_of_nonneg_left u D.lo.le,r]
  have j := mul_le_mul_of_nonneg_left (w.positive (Fact.out : p.Prime).pos).le (D.r_pos p).le
  unfold leftOver reserveMass
  split <;> linarith only [r,j,many_nonneg w.lo]

def required (p : ℕ) (a b : ℝ) (η : Bool) := min (pois b 1) (D.leftOver p a b η)

theorem allocation (d : D.a ≤ 1/4) (w : Window a b)
    (q : 0 ≤ P) (f : P + D.r p * pois a p ≤ D.a^2 * many a) :
    Nonempty (D.Allocation (D.leftOver p a b η) P (D.mixed a) (D.required p a b η)) := by
  obtain ⟨s,t⟩ := D.residual_bounds (η := η) d w q f
  have l : 0 ≤ D.leftOver p a b η :=
    nonneg_of_mul_nonneg_right (le_trans (by positivity) s) D.lo
  exact D.assign (le_min ((pois_law w.lo).nonneg _) l) (min_le_right _ _) q s
    ((mul_le_mul_of_nonneg_left t D.lo.le).trans (D.mixed_enough d w))

lemma unfilled (p : ℕ) (a b : ℝ) (η : Bool) :
    pois b 1 - D.required p a b η = max (pois b 1 - D.leftOver p a b η) 0 := by
  unfold required
  rcases le_total (pois b 1) (D.leftOver p a b η) with h|h
  · rw [min_eq_left h,sub_self,max_eq_right (sub_nonpos.mpr h)]
  rw [min_eq_right h,max_eq_left (sub_nonneg.mpr h)]

lemma unfilled_delete (p : ℕ) (a b : ℝ) :
    pois b 1 - D.required p a b false = D.gapLoss p a b := by
  rw [unfilled]
  simp only [gapLoss,leftOver,reserveMass,many,tail_two,Bool.false_eq_true,ite_false]
  congr 1
  ring

lemma unfilled_retain (w : Window a b) (p : ℕ) [Fact p.Prime] :
    pois b 1 - D.required p a b true ≤ D.retainedLoss p a b := by
  rw [unfilled,retainedLoss]
  refine max_le ?_ (mul_nonneg (D.r_pos _).le (sub_nonneg.mpr (w.positive (Fact.out : p.Prime).pos).le))
  simp only [leftOver,reserveMass,many,tail_two,ite_true]
  linarith only [w.empty]

end Density
end EquivariantThinning.Tori.Late.Cycle
