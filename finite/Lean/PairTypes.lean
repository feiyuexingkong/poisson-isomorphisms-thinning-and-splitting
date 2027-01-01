module

public import TrialLow

@[expose] public section

/-!
# Three outcomes for a pair

The third type is the complement of two disjoint whole-pair events.
Its mass may vanish. All three indicators are defined on every tuple.
-/
open MeasureTheory Set Filter Function Real IIDCloud PoissonGroups EquivariantThinning.Cube
noncomputable section
namespace FinitePoissonSplitting
namespace Trial

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} {α β : ℝ} {m n : ℕ}

def Mask.complement [IsProbabilityMeasure ν] (A : Mask ν m α) :
    Mask ν m (1-α) where
  E := A.Eᶜ
  measurable := A.measurable.compl
  size := A.size
  lo := sub_nonneg.mpr A.hi
  hi := sub_le_self _ A.lo
  marginal f hf := by
    have e (x : Tuple S m) : hit A.Eᶜ x = 1 - hit A.E x := by
      by_cases hx : x ∈ A.E <;> simp [hit,hx]
    have i := EquivariantThinning.Boxes.int_bdd (μ := iid ν m) hf.1 hf.2.1
    have j := integral_bdd_mul (μ := iid ν m) (hit_meas A.measurable) (hit_norm _)
      hf.1 hf.2.1
    simp only [e,sub_mul,one_mul,integral_sub i j,A.marginal f hf]

lemma Mask.complement_view [IsProbabilityMeasure ν] (A : Mask ν m α)
    (e : Port m n) (x : Tuple S n) :
    A.complement.view e x = 1 - A.view e x := by
  by_cases hx : x ∘ e ∈ A.E <;> simp [view,complement,hit,hx]

lemma Mask.complement_excess [IsProbabilityMeasure ν] [MeasurableEq S] (A : Mask ν m α)
    {U : Set (Cloud S)} (hu : MeasurableSet U) :
    A.complement.excessIntegral U = -A.excessIntegral U := by
  have e (x : Tuple S m) : hit A.complement.E x = 1 - hit A.E x := by
    by_cases hx : x ∈ A.E <;> simp [complement,hit,hx]
  have i := EquivariantThinning.Boxes.int_bdd (μ := iid ν m)
    (score_meas hu) (fun _ => score_bound U _)
  have j := integral_bdd_mul (μ := iid ν m) (hit_meas A.measurable) (hit_norm _)
    (score_meas hu) (fun _ => score_bound U _)
  simp only [excessIntegral,e,sub_mul,one_mul,integral_sub i j,PoissonGroups.base]
  ring

def three (a b c : ℝ) : Fin 3 → ℝ
  | 0 => a
  | 1 => b
  | 2 => c

abbrev freq (α β : ℝ) := three α β (1-α-β)

structure PairTypes (ν : Measure S) (α β : ℝ) where
  A : Mask ν 2 α
  B : Mask ν 2 β
  disj : ∀ x, x ∈ A.E → x ∉ B.E
  bound : α+β ≤ 1

namespace PairTypes
variable (D : PairTypes ν α β)

def rest (D : PairTypes ν α β) : Set (Tuple S 2) := (D.A.E ∪ D.B.E)ᶜ

lemma rest_hit (x : Tuple S 2) :
    hit D.rest x = 1 - hit D.A.E x - hit D.B.E x := by
  by_cases h : x ∈ D.A.E
  · simp [rest,hit,h,D.disj x h]
  by_cases k : x ∈ D.B.E <;> simp [rest,hit,h,k]

variable [IsProbabilityMeasure ν]

def R : Mask ν 2 (1-α-β) where
  E := D.rest
  measurable := (D.A.measurable.union D.B.measurable).compl
  size := by decide
  lo := by linarith [D.bound]
  hi := by linarith [D.A.lo,D.B.lo]
  marginal f hf := by
    have i := EquivariantThinning.Boxes.int_bdd (μ := iid ν 2) hf.1 hf.2.1
    have j := integral_bdd_mul (μ := iid ν 2) (hit_meas D.A.measurable) (hit_norm _)
      hf.1 hf.2.1
    have k := integral_bdd_mul (μ := iid ν 2) (hit_meas D.B.measurable) (hit_norm _)
      hf.1 hf.2.1
    simp only [D.rest_hit,sub_mul,one_mul]
    rw [integral_sub (i.sub' j) k,integral_sub i j,D.A.marginal f hf,D.B.marginal f hf]

def mask : (i : Fin 3) → Mask ν 2 (freq α β i)
  | 0 => D.A
  | 1 => D.B
  | 2 => D.R

lemma view_sum (e : Port 2 n) (x : Tuple S n) :
    ∑ i, (D.mask i).view e x = 1 := by
  rw [Fin.sum_univ_three]
  change hit D.A.E (x ∘ e) + hit D.B.E (x ∘ e) + hit D.rest (x ∘ e) = 1
  rw [D.rest_hit]
  ring

variable [MeasurableEq S]

lemma excess_sum {U : Set (Cloud S)} (hu : MeasurableSet U) :
    ∑ i, (D.mask i).excessIntegral U = 0 := by
  have i := EquivariantThinning.Boxes.int_bdd (μ := iid ν 2)
    (score_meas hu) (fun _ => score_bound U _)
  have j := integral_bdd_mul (μ := iid ν 2) (hit_meas D.A.measurable) (hit_norm _)
    (score_meas hu) (fun _ => score_bound U _)
  have k := integral_bdd_mul (μ := iid ν 2) (hit_meas D.B.measurable) (hit_norm _)
    (score_meas hu) (fun _ => score_bound U _)
  rw [Fin.sum_univ_three]
  change D.A.excessIntegral U + D.B.excessIntegral U + D.R.excessIntegral U = 0
  have e : D.R.E = D.rest := rfl
  simp only [Mask.excessIntegral,e,D.rest_hit,sub_mul,one_mul,PoissonGroups.base]
  rw [integral_sub (i.sub' j) k, integral_sub i j]
  ring

end PairTypes

variable [StandardBorelSpace S]

lemma both_endpoints (ν : Measure S) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    {P : ℝ} {t : Slot 2 → ℝ} (m : ConstantMass P t)
    (ha : t (initial 2).all / P = α) (hb : t (terminal 2).all / P = β)
    (h : α+β ≤ 1) :
    ∃ (T : Outputs S 2) (D : PairTypes ν α β),
      (∀ U, MeasurableSet U → outcome ν P T.f U = target ν t (initial 2) U +
        P * D.A.excessIntegral U) ∧
      (∀ U, MeasurableSet U → outcome ν P T.g U = target ν t (terminal 2) U +
        P * D.B.excessIntegral U) := by
  subst α β
  obtain ⟨D,r⟩ := realize ν (m.batch S)
  have ha : t (initial 2).all / P ≤ 1 := by
    linarith [div_nonneg (m.nonneg (terminal 2).all) m.pos.le]
  have hb : t (terminal 2).all / P ≤ 1 := by
    linarith [div_nonneg (m.nonneg (initial 2).all) m.pos.le]
  let C : PairTypes ν (t (initial 2).all / P) (t (terminal 2).all / P) :=
    ⟨m.mask r _ (by decide) ha,m.mask r _ (by decide) hb,
      fun x ⟨p,hp⟩ ⟨q,hq⟩ =>
        (show (initial 2).all ≠ (terminal 2).all by decide) (D.unique x _ _ _ _ hp hq).1,h⟩
  exact ⟨realized D,C,
    fun _ u => m.plus_mask r (initial_terminal _) (by decide) ha sample u,
    fun _ u => m.plus_mask r (initial_terminal _).swap (by decide) hb (fun _ => ∅) u⟩

end Trial
end FinitePoissonSplitting
