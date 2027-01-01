module

public import TrialOutput

@[expose] public section

/-! # Whole samples on the two small layers -/
open MeasureTheory Set Filter Function Real IIDCloud PoissonGroups EquivariantThinning.Cube
noncomputable section
namespace FinitePoissonSplitting
namespace Trial

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} {n : ℕ} {P : ℝ}
  {L R : Side n} {t : Slot n → ℝ} {U : Set (Cloud S)}

structure ConstantMass (P : ℝ) (t : Slot n → ℝ) : Prop where
  pos : 0 < P
  nonneg : ∀ k, 0 ≤ t k
  total : ∑ k, t k = P

namespace ConstantMass

variable (m : ConstantMass P t)

def batch (m : ConstantMass P t) (S : Type*) [MeasurableSpace S] : Batch S n P where
  w k _ := t k
  meas _ := measurable_const
  nonneg k _ := m.nonneg k
  total x := by
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum,m.total,num]
  pos := m.pos

variable [IsProbabilityMeasure ν] {D : Decision ν ∅ n (Slot n)}

def mask (r : Implements (m.batch S) D) (L : Side n) (hn : 1 < n)
    (h : t L.all / P ≤ 1) : Mask ν n (t L.all/P) :=
  fromEndpoint (Implements.endpoint L.all (u := t L.all) (fun _ => rfl) r)
    hn m.pos (div_nonneg (m.nonneg _) m.pos.le) h

variable [MeasurableEq S] [NullSingletonClass ν]

lemma ordinary (r : Implements (m.batch S) D) (H : Partners L R)
    (d : LabelRule S n) (hu : MeasurableSet U) :
    outcome ν P (D.respond L d) U = target ν t L U +
      (P * D.cell L U L.all - t L.all * base ν U n) := by
  have e (k : Slot n) : P * D.cell L U k = t k * base ν U (L.size k) +
      if k = L.all then P * D.cell L U L.all - t L.all * base ν U n else 0 := by
    by_cases ek : k = L.all
    · subst k
      rw [ite_eq_left rfl,L.all_size]
      ring
    have hk : 0 < (R.size k).val := Nat.pos_of_ne_zero (fun h => ek (H.eq_all h))
    rw [ite_eq_right ek,add_zero,r.proper_cell H hu k hk]
    change (∫ x, t k * score U (x ∘ L.port k) ∂iid ν n) = _
    rw [integral_const_mul,Correction.proj_integral _ (score_meas hu)]
    rfl
  rw [outcome,D.response_integral L U d hu,Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun k _ => e k), Finset.sum_add_distrib]
  simp [target]

lemma zero_ordinary (r : Implements (m.batch S) D) (H : Partners L R)
    (hn : 0 < n) (hz : t L.all = 0) (d : LabelRule S n) (hu : MeasurableSet U) :
    outcome ν P (D.respond L d) U = target ν t L U := by
  rw [m.ordinary r H d hu,r.zero_cell L hu hn (fun _ => hz),hz,mul_zero,zero_mul,sub_zero,
    add_zero]

lemma plus_mask (r : Implements (m.batch S) D) (H : Partners L R)
    (hn : 1 < n) (h : t L.all / P ≤ 1) (d : LabelRule S n) (hu : MeasurableSet U) :
    outcome ν P (D.respond L d) U = target ν t L U +
      P * (m.mask r L hn h).excessIntegral U := by
  rw [m.ordinary r H d hu,D.cell_all L _ hu,Mask.excessIntegral]
  have hp := m.pos
  have e : (m.mask r L hn h).E = D.event L.all := rfl
  rw [e,mul_sub P,← mul_assoc P,mul_div_cancel₀ _ hp.ne']

end ConstantMass

variable [StandardBorelSpace S] [IsProbabilityMeasure ν] [NullSingletonClass ν]

lemma endpoint_left (ν : Measure S) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (m : ConstantMass P t) (hn : 1 < n) {u : ℝ} (hu : t (initial n).all = u)
    (h : u/P ≤ 1) (hz : t (terminal n).all = 0) :
    ∃ (T : Outputs S n) (A : Mask ν n (u/P)),
      (∀ U, MeasurableSet U → outcome ν P T.f U = target ν t (initial n) U +
        P * A.excessIntegral U) ∧
      (∀ U, MeasurableSet U → outcome ν P T.g U = target ν t (terminal n) U) := by
  subst u
  have : NeZero n := ⟨by omega⟩
  obtain ⟨D,r⟩ := realize ν (m.batch S)
  exact ⟨realized D,m.mask r _ hn h,
    fun _ u => m.plus_mask r (initial_terminal _) hn h sample u,
    fun _ u => m.zero_ordinary r (initial_terminal _).swap (by omega) hz (fun _ => ∅) u⟩

lemma endpoint_right (ν : Measure S) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (m : ConstantMass P t) (hn : 1 < n) {u : ℝ} (hu : t (terminal n).all = u)
    (h : u/P ≤ 1) (hz : t (initial n).all = 0) :
    ∃ (T : Outputs S n) (A : Mask ν n (u/P)),
      (∀ U, MeasurableSet U → outcome ν P T.f U = target ν t (initial n) U) ∧
      (∀ U, MeasurableSet U → outcome ν P T.g U = target ν t (terminal n) U +
        P * A.excessIntegral U) := by
  subst u
  have : NeZero n := ⟨by omega⟩
  obtain ⟨D,r⟩ := realize ν (m.batch S)
  exact ⟨realized D,m.mask r _ hn h,
    fun _ u => m.zero_ordinary r (initial_terminal _) (by omega) hz sample u,
    fun _ u => m.plus_mask r (initial_terminal _).swap hn h (fun _ => ∅) u⟩

end Trial
end FinitePoissonSplitting
