module

public import RareValue

@[expose] public section

/-!
# The exact interval of all feasible targets and the loss at the unrestricted endpoint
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

open Real
variable {a b : ℝ}

def edge (p : ℕ) (a : ℝ) := a - log (1 + a + (D.a * a / p)^p)

lemma edge_eq (p : ℕ) [Fact p.Prime] (h : 0 ≤ a) :
    pois (D.edge p a) 0 = pois a 0 + pois a 1 + D.r p * pois a p := by
  have l := D.lo
  rw [← D.E_prob p h,E,stratum_prob _ h,rare_mass,edge,pois_zero,neg_sub,sub_eq_add_neg,
    add_comm,exp_add,exp_log (by positivity),pois_zero,pois_one]
  ring

lemma edge_lt (p : ℕ) [Fact p.Prime] (h : 0 < a) : D.edge p a < U a := by
  rw [← neg_lt_neg_iff,← exp_lt_exp,← pois_zero (D.edge p a),D.edge_eq p h.le,empty_sum h.le]
  exact lt_add_of_pos_right _ (mul_pos (D.r_pos _) (by unfold pois; positivity))

lemma edge_nonneg (p : ℕ) [Fact p.Prime] (d : D.a ≤ 1/4) (h : 0 < a) (l : a ≤ 1) :
    0 ≤ D.edge p a := by
  have lo := mul_nonneg D.lo.le h.le
  have u : D.a * a / p ≤ a / 4 := by
    have f := mul_le_mul_of_nonneg_right (D.leaf_low d p) h.le
    linarith only [show D.a * a / p = D.a / p * a by ring,f]
  have b : (D.a * a / p)^p ≤ (a/4)^2 :=
    le_trans (pow_le_pow_left₀ (by positivity) u _) (pow_le_pow_of_le_one (by positivity)
      (by linarith only [l]) (Fact.out : p.Prime).two_le)
  rw [edge,sub_nonneg,Real.log_le_iff_le_exp (by positivity)]
  exact le_trans (by nlinarith only [b,sq_nonneg a]) (quadratic_le_exp_of_nonneg h.le)

lemma gap_iff (p : ℕ) [Fact p.Prime] (h : 0 ≤ a) (b : ℝ) :
    D.gapLoss p a b ≤ 0 ↔ b ≤ D.edge p a := by
  rw [gapLoss,max_le_iff,and_iff_left le_rfl,sub_nonpos,← D.edge_eq p h,
    pois_zero,pois_zero,exp_le_exp,neg_le_neg_iff]

lemma zero_feasible (p : ℕ) [Fact p.Prime] (d : D.a ≤ 1/4) (w : Window a b)
    (h : D.gapLoss p a b ≤ 0) :
    Feasible (D.law p) (D.group p) (pois a) (pois b) := by
  obtain ⟨T,t,e⟩ := D.cost_bound p d w false
  have _ := out_prob (D.law p) (pois_law w.pos.le) t
  have _ := D.prob p w.lo
  refine ⟨T,t,?_⟩
  ext B m
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  exact sub_eq_zero.mp (abs_nonpos_iff.mp ((abs_le_dist m).trans (e.trans h)))

theorem exact_band (p : ℕ) [Fact p.Prime] (d : D.a ≤ 1/4)
    (ha : 0 < a) (u : a ≤ 1) (hb : 0 ≤ b) (s : b < a) :
    Feasible (D.law p) (D.group p) (pois a) (pois b) ↔ b ≤ D.edge p a := by
  constructor
  · intro e
    have w : Window a b := ⟨ha,u,hb,(low_band _ ha u hb s).mp (feasible_mono (Set.empty_subset _) e)⟩
    have k := (D.exact_cost p d w).symm.trans (feasible_price e)
    have y : 0 < D.retainedLoss p a b :=
      mul_pos (D.r_pos p) (sub_pos.mpr (w.positive (Fact.out : p.Prime).pos))
    exact (D.gap_iff p ha.le b).mp ((min_le_iff.mp k.le).resolve_right y.not_ge)
  intro e
  exact D.zero_feasible p d ⟨ha,u,hb,e.trans (D.edge_lt p ha).le⟩ ((D.gap_iff p ha.le b).mpr e)

theorem late_band (p : ℕ) [Fact p.Prime] (d : D.a ≤ 1/4) (ha : 0 < a) (u : a ≤ 1) :
    {b ∈ Ico 0 a | Feasible (D.law p) (D.group p) (pois a) (pois b)} =
      Icc 0 (a - log (1 + a + (D.a * a / p)^p)) := by
  ext b
  refine ⟨fun h => ⟨h.1.1,(D.exact_band p d ha u h.1.1 h.1.2).mp h.2⟩,fun h => ?_⟩
  have t := (show b ≤ D.edge p a from h.2).trans_lt ((D.edge_lt p ha).trans (U_lt_self ha))
  exact ⟨⟨h.1,t⟩,(D.exact_band p d ha u h.1 t).mpr h.2⟩

theorem endpoint_value (p : ℕ) [Fact p.Prime] (d : D.a ≤ 1/4) (ha : 0 < a) (u : a ≤ 1) :
    best (D.law p) (D.group p) (pois a) (pois (U a)) = D.r p * (pois a p - pois (U a) p) := by
  rw [D.exact_cost p d ⟨ha,u,U_nonneg ha.le,le_rfl⟩,minimum]
  apply min_eq_right
  rw [gapLoss,pois_zero (U a),empty_sum ha.le,add_sub_cancel_left]
  exact (mul_le_mul_of_nonneg_left (sub_le_self _ ((pois_law (U_nonneg ha.le)).nonneg p))
    (D.r_pos p).le).trans (le_max_left _ _)

theorem not_universal (p : ℕ) [Fact p.Prime] (d : D.a ≤ 1/4) :
    ¬ Universal (D.law p) (D.group p) := by
  intro v
  have l := U_pos zero_lt_one
  have h := U_lt_self zero_lt_one
  have x := v _ _ l h ((low_band _ zero_lt_one le_rfl l.le h).mpr le_rfl)
  exact (D.edge_lt p zero_lt_one).not_ge ((D.exact_band p d zero_lt_one le_rfl l.le h).mp x)

end Density
end EquivariantThinning.Tori.Late.Cycle
