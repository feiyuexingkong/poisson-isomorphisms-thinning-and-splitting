module

public import RarePolicy

@[expose] public section

/-!
# Attainment and exact value of the rare-orbit total variation error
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

variable {a b : ℝ} {B : Set (Cloud (X p))}

def cost (p : ℕ) (a b : ℝ) (η : Bool) :=
  if η then D.retainedLoss p a b else D.gapLoss p a b

lemma single_deficit (w : Window a b) (η : Bool) (B : Set (Cloud (X p))) :
    (pois b 1 - D.required p a b η) * pointProb (D.law p) 1 B ∈ Icc 0 (D.cost p a b η) := by
  have r : 0 ≤ pois b 1 - D.required p a b η := sub_nonneg.mpr (min_le_left _ _)
  refine ⟨mul_nonneg r measureReal_nonneg,(mul_le_of_le_one_right r measureReal_le_one).trans ?_⟩
  cases η
  · exact (D.unfilled_delete p a b).le
  exact D.unfilled_retain w p

lemma rare_excess (w : Window a b) (η : Bool) (m : MeasurableSet B) :
    (if η then (D.input p a).real (D.E p ∩ B) else 0) -
    (if η then (D.input p b).real (D.E p ∩ B) else 0) ∈ Icc 0 (D.cost p a b η) := by
  cases η with
  | false =>
    rw [ite_eq_right (by decide : false ≠ true),ite_eq_right (by decide : false ≠ true),sub_zero,
      cost,ite_eq_right (by decide : false ≠ true),gapLoss]
    exact ⟨le_rfl,le_max_right _ _⟩
  | true =>
    have u : pointProb (D.law p) p (D.E p ∩ B) ≤ D.r p := by
      rw [← D.iid_E]
      exact point_mono inter_subset_left
    have h := sub_nonneg.mpr (w.positive (Fact.out : p.Prime).pos).le
    rw [ite_eq_left rfl,ite_eq_left rfl,D.rare_event w.pos.le m,D.rare_event w.lo m,
      ← sub_mul,mul_comm]
    exact ⟨mul_nonneg measureReal_nonneg h,mul_le_mul_of_nonneg_right u h⟩

theorem cost_bound (p : ℕ) [Fact p.Prime] (d : D.a ≤ 1/4) (w : Window a b) (η : Bool) :
    ∃ T, Thinning (D.group p) T ∧ loss (D.law p) (pois a) (pois b) T ≤ D.cost p a b η := by
  obtain ⟨T,r,H⟩ := D.decision_rule p d w η
  have _ := out_prob (D.law p) (pois_law w.pos.le) r
  have _ := D.prob p w.lo
  refine ⟨T,r,dist_noempty ∅ ?_⟩
  intro B m no
  have e : ((D.input p a).map T).real B = (D.input p a).real (T ⁻¹' B) := by
    rw [measureReal_def,Measure.map_apply r.meas m,measureReal_def]
  change |((D.input p a).map T).real B - (D.input p b).real B| ≤ _
  rw [e,H B m no,D.listed_mass w.lo η m no,abs_le]
  have l := D.single_deficit w η B
  have c := D.rare_excess w η m
  constructor <;> linarith only [l.1,l.2,c.1,c.2]

theorem minimum_attained (p : ℕ) [Fact p.Prime] (d : D.a ≤ 1/4) (w : Window a b) :
    ∃ T, Thinning (D.group p) T ∧ loss (D.law p) (pois a) (pois b) T = D.minimum p a b := by
  obtain ⟨η,e⟩ : ∃ η, D.cost p a b η = D.minimum p a b := by
    rcases le_total (D.gapLoss p a b) (D.retainedLoss p a b) with q|q
    · exact ⟨false,(min_eq_left q).symm⟩
    exact ⟨true,(min_eq_right q).symm⟩
  obtain ⟨T,r,h⟩ := D.cost_bound p d w η
  exact ⟨T,r,le_antisymm (h.trans_eq e) (D.minimum_lower d w r)⟩

theorem exact_cost (p : ℕ) [Fact p.Prime] (d : D.a ≤ 1/4) (w : Window a b) :
    best (D.law p) (D.group p) (pois a) (pois b) = D.minimum p a b := by
  obtain ⟨_,r,h⟩ := D.minimum_attained p d w
  exact le_antisymm ((best_le r).trans_eq h) (le_best fun _ u => D.minimum_lower d w u)

theorem late_tv (p : ℕ) [Fact p.Prime] (d : D.a ≤ 1/4) (ha : 0 < a) (u : a ≤ 1)
    {t : ℝ} (l : 0 ≤ t) (h : t ≤ 1) :
    best (D.law p) (D.group p) (pois a) (pois (t * U a)) =
      min (max (pois a 0 + pois a 1 + D.r p * pois a p - pois (t * U a) 0) 0)
        (D.r p * (pois a p - pois (t * U a) p)) :=
  D.exact_cost p d ⟨ha,u,mul_nonneg l (U_nonneg ha.le),mul_le_of_le_one_left (U_nonneg ha.le) h⟩

end Density
end EquivariantThinning.Tori.Late.Cycle
