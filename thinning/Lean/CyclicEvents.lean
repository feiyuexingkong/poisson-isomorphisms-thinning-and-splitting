module

public import CentralDispatch

@[expose] public section

/-!
# Invariant thresholds on the count-vector partition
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

def fiber (P : Vec p → Prop) := {C : Cloud (X p) | P (D.shape C)}

def sliceCut (f : Vec p → ℝ) := {C ∈ D.fiber active | D.coin C < f (D.shape C)}

def StableTest (P : Vec p → Prop) := ∀ {y z : Vec p} {k : ZMod p},
  (∀ i, y (shift k i) = z i) → (P y ↔ P z)

def StableRate (f : Vec p → ℝ) := ∀ {y z : Vec p} {k : ZMod p},
  (∀ i, y (shift k i) = z i) → f y = f z

structure Invariant (A : Set (Cloud (X p))) : Prop where
  meas : MeasurableSet A
  stable : ∀ g ∈ D.group p, ∀ C, C.move g ∈ A ↔ C ∈ A

lemma fiber_meas (P : Vec p → Prop) : MeasurableSet (D.fiber P) :=
  D.shape_meas p (Set.to_countable {z | P z}).measurableSet

lemma fiber_ok {P : Vec p → Prop} (h : StableTest P) : D.Invariant (D.fiber P) := by
  refine ⟨D.fiber_meas _,?_⟩
  intro g t C
  obtain ⟨_,v⟩ := D.shape_move t
  exact h (v C)

lemma active_ok (p : ℕ) [Fact p.Prime] : D.Invariant (D.fiber (active (p := p))) := by
  apply D.fiber_ok
  intro y z k h
  obtain ⟨a,b,_⟩ := shift_equal h
  rw [active,active,a,b]

lemma slice_ok {f : Vec p → ℝ} (h : StableRate f) : D.Invariant (D.sliceCut f) := by
  have m : Measurable f := measurable_of_countable _
  refine ⟨(D.active_ok p).meas.inter (measurableSet_lt (D.coin_meas p) (m.comp (D.shape_meas p))),?_⟩
  intro g r C
  obtain ⟨_,t⟩ := D.shape_move r
  simp only [sliceCut,mem_ofPred_eq,(D.active_ok p).stable g r,D.coin_move r,h (t C)]

variable {A B : Set (Cloud (X p))}

lemma Invariant.diff {D : Density} (a : D.Invariant A) (b : D.Invariant B) :
    D.Invariant (A \ B) :=
  ⟨a.meas.diff b.meas,fun _ h C => by simp only [Set.mem_sdiff,a.stable _ h,b.stable _ h]⟩

lemma Invariant.inter {D : Density} (a : D.Invariant A) (b : D.Invariant B) :
    D.Invariant (A ∩ B) :=
  ⟨a.meas.inter b.meas,fun _ h C => and_congr (a.stable _ h C) (b.stable _ h C)⟩

lemma Invariant.union {D : Density} (a : D.Invariant A) (b : D.Invariant B) :
    D.Invariant (A ∪ B) :=
  ⟨a.meas.union b.meas,fun _ h C => or_congr (a.stable _ h C) (b.stable _ h C)⟩

lemma pure_ok (p : ℕ) [Fact p.Prime] : D.Invariant (D.pure p) := by
  refine ⟨D.pure_meas _,?_⟩
  intro g h C
  simp only [pure,mem_ofPred_eq,card_move,(D.core_valid _).equiv g h]

lemma rare_ok (p : ℕ) [Fact p.Prime] : D.Invariant (D.E p) :=
  ⟨D.E_meas _,fun _ h => D.E_stable h⟩

lemma ordinary_ok (p : ℕ) [Fact p.Prime] : D.Invariant (D.ordinary p) :=
  (D.pure_ok _).diff (D.rare_ok _)

lemma fiber_conditional (z : Vec p) (P : Vec p → Prop) :
    (D.conditionalLaw z).real (D.fiber P) = if P z then 1 else 0 := by
  have e : D.fiber P =ᵐ[D.conditionalLaw z] {_C | P z} := by
    filter_upwards [D.conditional_shape z] with C h
    simp [fiber,h]
  rw [measureReal_congr e]
  by_cases t : P z <;> simp [t,Measure.real]

lemma slice_conditional (z : Vec p) {f : Vec p → ℝ} (v : ∀ y, f y ∈ Icc (0:ℝ) 1) :
    (D.conditionalLaw z).real (D.sliceCut f) = if active z then f z else 0 := by
  by_cases h : active z
  · rw [ite_eq_left h,← D.cut_law z h _ (v z)]
    apply measureReal_congr
    filter_upwards [D.conditional_shape z] with C e
    simp [sliceCut,fiber,e,h]
  have e : D.sliceCut f =ᵐ[D.conditionalLaw z] ∅ := by
    filter_upwards [D.conditional_shape z] with C e
    simp [sliceCut,fiber,e,h]
  rw [measureReal_congr e,measureReal_empty,ite_eq_right h]

end Density
end EquivariantThinning.Tori.Late.Cycle
