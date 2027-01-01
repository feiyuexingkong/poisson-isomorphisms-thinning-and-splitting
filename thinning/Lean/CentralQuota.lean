module

public import CentralSupply

@[expose] public section

/-!
# Invariance of the rare-row exception and the reservation cut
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

def wanted (η : Bool) (z : Vec p) := 2 ≤ CircleRows.length z ∧ ¬(η = true ∧ z = once)

def quota (a b : ℝ) (η : Bool) (z : Vec p) :=
  if wanted η z then D.ratio a b z else 0

variable {a b : ℝ} {η : Bool}

lemma quota_range (d : D.a ≤ 1/4) (w : Window a b) (η : Bool) (z : Vec p) :
    D.quota a b η z ∈ Icc (0:ℝ) 1 := by
  unfold quota
  split
  · rename_i h
    exact D.ratio_range d w z h.1
  exact ⟨le_rfl,zero_le_one⟩

lemma quota_mass (h : 0 < a) (b : ℝ) (η : Bool) (z : Vec p) :
    (D.model p).rowProb a (plus z) * D.quota a b η z =
      if wanted η z then (D.model p).rowProb b z else 0 := by
  unfold quota
  split
  · exact D.ratio_eq h _ _
  exact mul_zero _

lemma shift_equal {z y : Vec p} {k : ZMod p} (r : ∀ i, y (shift k i) = z i) :
    CircleRows.length y = CircleRows.length z ∧ y none = z none ∧ (y = once ↔ z = once) := by
  refine ⟨(Fintype.sum_equiv (shift k) z y (fun i => (r i).symm)).symm,r none,?_⟩
  have v (i : L p) : once (shift k i) = once i := by cases i <;> rfl
  constructor
  · intro h
    exact funext fun i => by rw [← r i,h,v]
  intro h
  funext i
  obtain ⟨j,rfl⟩ := (shift k).surjective i
  rw [r,h,v]

omit [Fact p.Prime] in
lemma shift_less {z y : Vec p} {k : ZMod p} (r : ∀ i, y (shift k i) = z i) :
    ∀ i, less y (shift k i) = less z i := by
  intro i
  simp only [less,shift_eq,r]

lemma quota_stable (a b : ℝ) (η : Bool) {z y : Vec p} {k : ZMod p}
    (r : ∀ i, y (shift k i) = z i) : D.quota a b η y = D.quota a b η z := by
  obtain ⟨u,e,t⟩ := shift_equal r
  by_cases h : wanted η z
  · have q : wanted η y := by simpa only [wanted,u,t] using h
    rw [quota,quota,ite_eq_left q,ite_eq_left h,ratio,ratio,u,e]
  have q : ¬wanted η y := by simpa only [wanted,u,t] using h
  rw [quota,quota,ite_eq_right q,ite_eq_right h]

lemma quota_one {z : Vec p} (h : CircleRows.length z = 1) (a b : ℝ) (η : Bool) :
    D.quota a b η z = 0 := ite_eq_right (fun r => by have := r.1; omega)

end Density
end EquivariantThinning.Tori.Late.Cycle
