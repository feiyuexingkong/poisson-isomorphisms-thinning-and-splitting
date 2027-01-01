module

public import MixedDoublet

@[expose] public section

/-!
# Disjoint choices for the two singleton types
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

variable {a b x y : ℝ} {η : Bool}

def midRate (a b : ℝ) (η : Bool) (x : ℝ) (z : Vec p) :=
  D.highRate a b η z + if doublet z then x else 0

def endRate (a b : ℝ) (η : Bool) (x y : ℝ) (z : Vec p) :=
  D.midRate a b η x z + y * (1 - D.midRate a b η x z)

def midSet (p : ℕ) [Fact p.Prime] (a b : ℝ) (η : Bool) (x : ℝ) := D.sliceCut (D.midRate a b η x (p := p))

def endSet (p : ℕ) [Fact p.Prime] (a b : ℝ) (η : Bool) (x y : ℝ) :=
  D.sliceCut (D.endRate a b η x y (p := p))

def mixedChoice (p : ℕ) [Fact p.Prime] (a b : ℝ) (η : Bool) (x : ℝ) :=
  D.midSet p a b η x \ D.highSet p a b η

def centerChoice (p : ℕ) [Fact p.Prime] (a b : ℝ) (η : Bool) (x y : ℝ) :=
  D.endSet p a b η x y \ D.midSet p a b η x

lemma mid_stable (a b : ℝ) (η : Bool) (x : ℝ) : StableRate (D.midRate a b η x (p := p)) := by
  intro z t k r
  obtain ⟨u,v,_⟩ := shift_equal r
  have h : doublet z ↔ doublet t := by rw [doublet,doublet,u,v]
  rw [midRate,midRate,D.high_stable _ _ _ r]
  by_cases q : doublet z
  · rw [ite_eq_left q,ite_eq_left (h.mp q)]
  rw [ite_eq_right q,ite_eq_right (mt h.mpr q)]

lemma end_stable (a b : ℝ) (η : Bool) (x y : ℝ) : StableRate (D.endRate a b η x y (p := p)) := by
  intro z t k r
  rw [endRate,endRate,D.mid_stable _ _ _ _ r]

lemma mid_ok (p : ℕ) [Fact p.Prime] (a b : ℝ) (η : Bool) (x : ℝ) :
    D.Invariant (D.midSet p a b η x) := D.slice_ok (D.mid_stable _ _ _ _)

lemma end_ok (p : ℕ) [Fact p.Prime] (a b : ℝ) (η : Bool) (x y : ℝ) :
    D.Invariant (D.endSet p a b η x y) := D.slice_ok (D.end_stable _ _ _ _ _)

lemma mixedChoice_ok (p : ℕ) [Fact p.Prime] (a b : ℝ) (η : Bool) (x : ℝ) :
    D.Invariant (D.mixedChoice p a b η x) := (D.mid_ok _ _ _ _ _).diff (D.high_ok _ _ _ _)

lemma centerChoice_ok (p : ℕ) [Fact p.Prime] (a b : ℝ) (η : Bool) (x y : ℝ) :
    D.Invariant (D.centerChoice p a b η x y) := (D.end_ok _ _ _ _ _ _).diff (D.mid_ok _ _ _ _ _)

lemma mixed_subset : D.mixedChoice p a b η x ⊆ D.fiber doublet := by
  intro C h
  by_contra t
  refine h.2 ⟨h.1.1,?_⟩
  have q := h.1.2
  rw [midRate,ite_eq_right (show ¬doublet (D.shape C) from t),add_zero] at q
  exact q

lemma high_mid (hx : x ∈ Icc (0:ℝ) 1) : D.highSet p a b η ⊆ D.midSet p a b η x := by
  intro C h
  exact ⟨h.1,lt_of_lt_of_le h.2 (le_add_of_nonneg_right (ite_nonneg hx.1 le_rfl))⟩

lemma mid_range (d : D.a ≤ 1/4) (w : Window a b) (η : Bool)
    (hx : x ∈ Icc (0:ℝ) 1) (z : Vec p) : D.midRate a b η x z ∈ Icc (0:ℝ) 1 := by
  by_cases h : doublet z
  · rw [midRate,ite_eq_left h,D.doublet_no_high h,zero_add]
    exact hx
  rw [midRate,ite_eq_right h,add_zero]
  exact D.quota_range d w _ _

lemma mid_le_end (d : D.a ≤ 1/4) (w : Window a b) (η : Bool)
    (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (z : Vec p) :
    D.midRate a b η x z ≤ D.endRate a b η x y z :=
  le_add_of_nonneg_right (mul_nonneg hy.1 (sub_nonneg.mpr (D.mid_range d w _ hx z).2))

lemma mid_end (d : D.a ≤ 1/4) (w : Window a b)
    (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) : D.midSet p a b η x ⊆ D.endSet p a b η x y :=
  fun _ h => ⟨h.1,lt_of_lt_of_le h.2 (D.mid_le_end d w _ hx hy _)⟩

lemma end_range (d : D.a ≤ 1/4) (w : Window a b) (η : Bool)
    (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (z : Vec p) :
    D.endRate a b η x y z ∈ Icc (0:ℝ) 1 := by
  have m := D.mid_range d w η hx z
  refine ⟨m.1.trans (D.mid_le_end d w _ hx hy _),?_⟩
  rw [endRate]
  linarith only [mul_le_of_le_one_left (sub_nonneg.mpr m.2) hy.2]

end Density
end EquivariantThinning.Tori.Late.Cycle
