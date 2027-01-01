module

public import CycleSpace

@[expose] public section

/-!
# The simultaneous rotations and cyclic permutations as one action
-/
open MeasureTheory Set Filter IIDCloud
open scoped Classical
noncomputable section
namespace EquivariantThinning.Tori.Late.Cycle
open Cube EquivariantThinning.Ordering Repair

variable {p n : ℕ} [Fact p.Prime] {S : Type*} [MeasurableSpace S]

structure Density where
  a : ℝ
  lo : 0 < a
  hi : a < 1

namespace Density
variable (D : Density)

def c := 1-D.a

def w : L p → ℝ
  | none => D.c
  | some _ => D.a / p

lemma c_pos : 0 < D.c := sub_pos.mpr D.hi

lemma w_pos (i : L p) : 0 < D.w i := by
  cases i with
  | none => exact D.c_pos
  | some i => exact div_pos D.lo (Nat.cast_pos.mpr (Fact.out : p.Prime).pos)

lemma total : ∑ i : L p, D.w i = 1 := by
  rw [Fintype.sum_option]
  change D.c + ∑ _ : ZMod p, D.a / p = 1
  rw [Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,
    mul_div_cancel₀ _ (Nat.cast_pos.mpr (Fact.out : p.Prime).pos).ne',c,sub_add_cancel]

def model (p : ℕ) [Fact p.Prime] := Coordinates.family J J_nonempty (D.w (p := p)) D.w_pos D.total

lemma arcs (p : ℕ) [Fact p.Prime] : (D.model p).Arcs := Coordinates.arcs J J_nonempty _ _ _

def action (p : ℕ) [Fact p.Prime] : Action (D.model p) where
  rot := rot
  zero := rotate_zero
  add := rotate_add
  label := fun _ _ => rfl
  mass h i := by cases i <;> rfl
  comp := rot_preserves
  center i := by
    change ¬Coordinates.edge J i none
    rw [Coordinates.edge_iff_disjoint]
    obtain ⟨k,hk⟩ := J_nonempty i
    exact fun d => Finset.disjoint_left.mp d hk (Finset.mem_univ k)
  id := ⟨0,by ext : 1; exact funext (Coordinates.shift_zero _)⟩
  conjugate := by
    rintro h _ ⟨z,rfl⟩
    exact ⟨translate (spin h z),⟨_,rfl⟩,rot_translate h z⟩

abbrev group (p : ℕ) [Fact p.Prime] := (D.action p).group

abbrev law (p : ℕ) [Fact p.Prime] := (D.model p).law

lemma trans_mem (z : V p) : translate z ∈ D.group p := (D.action p).trans_mem ⟨_,rfl⟩

lemma rot_mem (h : ZMod p) : rot h ∈ D.group p := (D.action p).shift_mem _

lemma group_preserves : ∀ g ∈ D.group p, MeasurePreserving g (D.law p) (D.law p) := by
  rintro _ ⟨h,t,g,rfl⟩
  exact ((D.action p).rotate_law h).comp ((D.model p).law_preserving t g)

lemma center_preserves : ∀ g ∈ D.group p, MeasurePreserving g ((D.model p).comp none)
    ((D.model p).comp none) := by
  rintro _ ⟨h,t,g,rfl⟩
  exact ((D.action p).comp h none).comp ((D.model p).preserves t g _)

end Density

end EquivariantThinning.Tori.Late.Cycle
