module

public import SingletonChannels
public import FullPolicy

@[expose] public section

/-!
# A prescribed rare-orbit decision and its complete output law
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

open Pair Necessity

variable {a b : ℝ} {B : Set (Cloud (X p))}

theorem decision_rule (p : ℕ) [Fact p.Prime] (d : D.a ≤ 1/4) (w : Window a b) (η : Bool) :
    ∃ T, Thinning (D.group p) T ∧ ∀ B, MeasurableSet B → ∅ ∉ B →
      (D.input p a).real (T ⁻¹' B) =
        (D.input p b).real (D.fiber (wanted η) ∩ B) +
        D.required p a b η * pointProb (D.law p) 1 B +
        (if η then (D.input p a).real (D.E p ∩ B) else 0) := by
  obtain ⟨v⟩ := D.allocation (η := η) (P := D.ordinaryMass p a) d w measureReal_nonneg (D.ordinary_bound p w.pos.le)
  obtain ⟨T,r,H⟩ := D.raw_rule p w.pos.le b η v.usePure v.unitX v.y
  refine ⟨T,r,fun B m no => ?_⟩
  have l : (if v.usePure then D.mean false B * D.ordinaryMass p a else 0) =
      D.mean false B * (if v.usePure then D.ordinaryMass p a else 0) := by split <;> simp
  rw [H B m no,D.high_delivery d w η m,D.mixed_output d w η v.unitX m,
    D.center_output d w η v.unitX v.unitY m,D.ordinary_output w.pos.le m,v.torus,
    D.mean_law m,l]
  linear_combination (D.mean false B) * v.circles

lemma rare_event (h : 0 ≤ a) (m : MeasurableSet B) :
    (D.input p a).real (D.E p ∩ B) = pois a p * pointProb (D.law p) p (D.E p ∩ B) :=
  process_support _ (pois_law h) ((D.E_meas _).inter m) (n := p) (fun _ e => D.size_E e.1)

lemma listed_mass (h : 0 ≤ b) (η : Bool) (m : MeasurableSet B) (no : ∅ ∉ B) :
    (D.input p b).real (D.fiber (wanted η) ∩ B) =
      (D.input p b).real B - pois b 1 * pointProb (D.law p) 1 B -
      (if η then (D.input p b).real (D.E p ∩ B) else 0) := by
  have j : (D.input p b).real (oneSet B) = pois b 1 * pointProb (D.law p) 1 B := by
    rw [input,process_support _ (pois_law h) (oneSet_meas m)
      (show ∀ C ∈ oneSet B, C.card = 1 from fun _ q => q.2),pointProb_one _ (oneSet_meas m),
      show single ⁻¹' oneSet B = single ⁻¹' B by ext; simp [oneSet],pointProb_one _ m]
  have e : (D.input p b).real (high p ∩ B) =
      (D.input p b).real B - pois b 1 * pointProb (D.law p) 1 B := by
    rw [inter_comm,← j,eq_sub_iff_add_eq]
    exact (D.model p).target_total h m no
  rw [D.wanted_eq,← e]
  cases η with
  | false => simp
  | true =>
    have _ := D.prob p h
    have r : D.E p ∩ B ⊆ high p ∩ B := fun _ v => ⟨(D.E_pure v.1).1,v.2⟩
    have k : (high p \ D.E p) ∩ B = (high p ∩ B) \ (D.E p ∩ B) := by
      ext
      simp only [Set.mem_sdiff,mem_inter_iff]
      tauto
    rw [ite_eq_left rfl,ite_eq_left rfl,k,measureReal_sdiff r ((D.E_meas _).inter m)]

end Density
end EquivariantThinning.Tori.Late.Cycle
