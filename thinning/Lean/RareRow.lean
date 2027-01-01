module

public import BelowPrime
public import CountTails

@[expose] public section

/-!
# The rare component-count vector and its exact mass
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

def once : L p → ℕ
  | none => 0
  | some _ => 1

def stratum (z : L p → ℕ) := {C | counts ((D.model p).parts C) = z}

def E (p : ℕ) [Fact p.Prime] := D.stratum (once (p := p))

lemma stratum_meas (z : L p → ℕ) : MeasurableSet (D.stratum z) :=
  (counts_meas.comp (D.model p).parts_meas) (measurableSet_singleton _)

lemma E_meas (p : ℕ) [Fact p.Prime] : MeasurableSet (D.E p) := D.stratum_meas _

lemma stratum_prob {u : ℝ} (h : 0 ≤ u) (z : L p → ℕ) :
    (process (D.law p) (pois u)).real (D.stratum z) = (D.model p).rowProb u z := by
  have m : MeasurableSet (counts (S := X p) ⁻¹' {z}) := counts_meas (measurableSet_singleton _)
  let F := D.model p
  have r := F.restrict_vector h z
  have e : (Measure.pi (F.input u)) (counts ⁻¹' {z}) = ENNReal.ofReal (F.rowProb u z) := by
    rw [← Measure.restrict_apply_univ,r,smul_apply,smul_eq_mul,measure_univ,mul_one]
  have q : D.stratum z = F.parts ⁻¹' (counts ⁻¹' {z}) := rfl
  rw [q,measureReal_def,← Measure.map_apply F.parts_meas m,F.independent_parts h,e,
    ENNReal.toReal_ofReal (F.row_nonneg h z)]

lemma size_E {C : Cloud (X p)} (h : C ∈ D.E p) : C.card = p := by
  rw [← (D.model p).card_parts C,show counts ((D.model p).parts C) = once from h,
    CircleRows.length,Fintype.sum_option]
  change 0 + ∑ _ : ZMod p, (1:ℕ) = p
  simp [ZMod.card]

def r (p : ℕ) := (p.factorial : ℝ) * (D.a / p)^p

lemma r_pos (p : ℕ) [Fact p.Prime] : 0 < D.r p := by
  exact mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
    (pow_pos (div_pos D.lo (Nat.cast_pos.mpr (Fact.out : p.Prime).pos)) _)

lemma rare_mass (p : ℕ) [Fact p.Prime] (u : ℝ) :
    (D.model p).rowProb u once = Real.exp (-u) * (D.a * u / p)^p := by
  simp only [rowProb,pois,Finset.prod_div_distrib,Finset.prod_mul_distrib,← Real.exp_sum,
    Finset.sum_neg_distrib,← Finset.mul_sum,(D.model p).total,mul_one]
  rw [Fintype.prod_option,Fintype.prod_option]
  change Real.exp (-u) * ((u * D.c)^0 * ∏ _ : ZMod p, (u * (D.a / p))^1) /
    ((Nat.factorial 0:ℝ) * ∏ _ : ZMod p, (Nat.factorial 1:ℝ)) = _
  simp only [pow_zero,one_mul,pow_one,Finset.prod_const,Finset.card_univ,ZMod.card,Nat.factorial_zero,
    Nat.factorial_one,Nat.cast_one,one_pow,div_one,← mul_div_assoc,mul_comm u D.a]

lemma E_prob (p : ℕ) [Fact p.Prime] {u : ℝ} (h : 0 ≤ u) :
    (process (D.law p) (pois u)).real (D.E p) = D.r p * pois u p := by
  rw [E,stratum_prob _ h,rare_mass,r,pois]
  have e : D.a * u / p = (D.a / p) * u := by ring
  rw [e,mul_pow]
  have t := (Nat.cast_pos.mpr (Nat.factorial_pos p) : (0:ℝ) < p.factorial).ne'
  field_simp

end Density
end EquivariantThinning.Tori.Late.Cycle
