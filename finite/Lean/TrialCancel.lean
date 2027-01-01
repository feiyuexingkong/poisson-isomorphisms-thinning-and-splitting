module

public import Schedule

@[expose] public section

/-! # Absolute summability and cancellation of all layer discrepancies -/
open MeasureTheory Set Filter Function IIDCloud PoissonGroups EquivariantThinning.Cube
open UniversalPoisson.Codes
noncomputable section
namespace FinitePoissonSplitting
namespace Roles


open Trial
variable {S : Type*} [MeasurableSpace S] {ν : Measure S} {n : ℕ}
    {p q r : ℕ → ℝ} {t f : Table} {w : ℕ → Window} {U : Set (Cloud S)}

def shift (d : Source ν) (w : ℕ → Window) (U : Set (Cloud S)) (n : ℕ) :=
  if n = 0 then 0 else err d U n (w n)

lemma Window.cond_bounds (W : Window) [NeZero n] {x : Tuple Seed n → ℝ}
    (mx : Measurable x) (b : ∀ z, 0 ≤ x z ∧ x z ≤ 1) :
    0 ≤ W.conditional x ∧ W.conditional x ≤ 1 := by
  have bx (z) : ‖x z‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (b z).1]
    exact (b z).2
  have pos (z : Tuple Seed n) := sub_nonneg.mpr (W.scan_bounds z).2
  constructor
  · exact div_nonneg (integral_nonneg fun z => mul_nonneg (pos z) (b z).1)
      (sub_nonneg.mpr W.bounded)
  · rcases W.bounded.eq_or_lt with h|h
    · simp [Window.conditional,h]
    rw [← W.conditional_const (n := n) h]
    apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr W.bounded)
    refine integral_mono (integral_bdd_mul W.avoid_meas W.avoid_norm mx bx)
      (integral_bdd_mul W.avoid_meas W.avoid_norm measurable_const (by simp))
      (fun z => mul_le_mul_of_nonneg_left (b z).2 (pos z))

variable [MeasurableEq S] [IsProbabilityMeasure ν] {d : Source ν}

lemma shift_bound (d : Source ν) (w : ℕ → Window) (hu : MeasurableSet U) (n : ℕ) :
    ‖shift d w U n‖ ≤ 1 := by
  by_cases h : n = 0
  · simp [shift,h]
  have : NeZero n := ⟨h⟩
  have hc := (w n).cond_bounds (d.observe_ok hu n).1 (fun _ => hit_bounds _ _)
  have hm : 0 ≤ ∫ z, d.observed U n z ∂iid bank n := integral_nonneg fun _ => (hit_bounds _ _).1
  have he := base_bound (ν := ν) hu n
  rw [← d.observe_integral hu,Real.norm_eq_abs,abs_of_nonneg hm] at he
  rw [shift,ite_eq_right h,err,extra,Real.norm_eq_abs,abs_le]
  constructor <;> linarith

lemma TableLaw.no_empty (H : TableLaw p q r t) (hf : Credits p (rowEnd t) f) (j) :
    f 0 j = 0 := by
  have l := hf.upper 0 j
  rw [rowEnd,H.p0,need,ite_eq_right (by simp)] at l
  exact le_antisymm l (hf.nonneg _ _)

omit [MeasurableEq S] [IsProbabilityMeasure ν] in
lemma TableLaw.shifted (H : TableLaw p q r t) (hf : Credits p (rowEnd t) f)
    (d : Source ν) (w : ℕ → Window) (U : Set (Cloud S)) :
    delta d f w U = fun i j => f i j * shift d w U i := by
  funext i j
  by_cases h : i = 0
  · subst i
    simp [delta,H.no_empty hf]
  · simp [delta,shift,h]

lemma need_range {p u : ℝ} (hp : 0 ≤ p) : 0 ≤ need p u ∧ need p u ≤ p := by
  unfold need
  split <;> constructor <;> linarith

lemma Rule.sum (H : TableLaw p q r t) (hf : Credits p (rowEnd t) f)
    {F : ∀ n, LabelRule S n} (h : ∀ n, Rule d p t f w n (F n)) (hu : MeasurableSet U) :
    HasSum (fun n => outcome ν (p n) (F n) U) (∑' i, q i * base ν U i) := by
  let s (i) := need (p i) (rowEnd t i)
  have bs (i) : 0 ≤ s i ∧ s i ≤ p i := need_range (H.p_nonneg i)
  have ss : Summable s := Summable.of_nonneg_of_le (fun i => (bs i).1) (fun i => (bs i).2) H.sp
  have bw := shift_bound d w hu
  have sw : Summable (fun n => s n * shift d w U n) := by
    apply Summable.of_norm_bounded ss
    intro i
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (bs i).1]
    exact mul_le_of_le_one_right (bs i).1 (bw i)
  have l := (Upper.diagonal_sum hf.nonneg hf.row ss bw).sub sw.hasSum
  rw [sub_self] at l
  have u := (Upper.diagonal_sum H.nonneg H.row H.sq (base_bound (ν := ν) hu)).add l
  rw [add_zero] at u
  refine u.congr_fun fun n => ?_
  have v := h n U hu
  rw [H.shifted hf] at v
  have e : s n * shift d w U n = need (p n) (t n 0) * err d U n (w n) := by
    by_cases h0 : n = 0
    · subst n
      simp [s,rowEnd,H.p0,need]
    · exact congrArg (_ * ·) (ite_eq_right h0)
  rw [e]
  linarith

end Roles
end FinitePoissonSplitting
