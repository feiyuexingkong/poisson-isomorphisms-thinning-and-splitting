module

public import TorusBridge

@[expose] public section

/-!
# A centre, its leaves, and the remaining labels
-/
open MeasureTheory Set Filter
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Tori
namespace Family
open Flow TV

variable {I S : Type*} [Fintype I] [MeasurableSpace S]
variable (F : Family I S)

structure Star where
  hub : I
  cover : ∀ i j, F.edge i j → i = hub ∨ j = hub

lemma weight_mono {X Y : Finset I} (p : X ⊆ Y) : F.weight X ≤ F.weight Y :=
  Finset.sum_le_sum_of_subset_of_nonneg p fun i _ _ => (F.pos i).le

lemma weight_drop {X Y : Finset I} (p : X ⊆ Y) : F.weight (Y \ X) = F.weight Y - F.weight X := by
  rw [eq_sub_iff_add_eq,weight,weight,weight,Finset.sum_sdiff p]

@[simp] lemma weight_singleton (i : I) : F.weight {i} = F.w i := Finset.sum_singleton _ _

namespace Star

variable {F} (T : F.Star)

def leaves := Finset.univ.filter (fun i => F.edge T.hub i)

def a := F.w T.hub
def b := F.weight T.leaves
def c := 1 - T.a - T.b

def L := min ((1 - T.a)/2) (1 - 2*T.a)

def Partition :=
  ∃ B : Finset I, B ⊆ T.leaves ∧ F.weight B ≤ T.L ∧ T.b - F.weight B ≤ T.L

def toHub (h : I → I → I) :=
  T.leaves.filter fun i => h T.hub i = T.hub

def orient (B : Finset I) (i j : I) :=
  if i = T.hub then (if j ∈ B then i else j) else if i ∈ B then j else i

lemma a_pos : 0 < T.a := F.pos _
lemma b_nonneg : 0 ≤ T.b := F.weight_nonneg _

@[simp] lemma mem_leaves (i) : i ∈ T.leaves ↔ F.edge T.hub i := by simp [leaves]

@[simp] lemma hub_not_mem : T.hub ∉ T.leaves := by simp [F.irrefl]

lemma other_iff {i j : I} (h : i ≠ T.hub) : F.edge i j ↔ j = T.hub ∧ i ∈ T.leaves := by
  refine ⟨fun p => ⟨(T.cover _ _ p).resolve_left h,(T.mem_leaves _).mpr ?_⟩,?_⟩
  · rw [← (T.cover _ _ p).resolve_left h]
    exact F.symm p
  · rintro ⟨rfl,e⟩
    exact F.symm ((T.mem_leaves _).mp e)

lemma toHub_sub (h) : T.toHub h ⊆ T.leaves := Finset.filter_subset _ _

lemma hub_out (h) : T.hub ∉ T.toHub h := fun p => T.hub_not_mem (T.toHub_sub h p)

lemma endpoint (B) : F.Endpoint (T.orient B) := by
  intro i j e
  rcases T.cover i j e with h|h
  · subst i
    have z := (F.edge_ne e).symm
    by_cases b : j ∈ B <;> simp [orient,z,b]
  · subst j
    have z := F.edge_ne e
    by_cases b : i ∈ B <;> simp [orient,z,b]

lemma toHub_orient {B} (p : B ⊆ T.leaves) : T.toHub (T.orient B) = B := by
  ext i
  by_cases e : i ∈ T.leaves
  · have z : i ≠ T.hub := fun d => T.hub_not_mem (d ▸ e)
    by_cases b : i ∈ B <;> simp [toHub,orient,z,b,(T.mem_leaves _).mp e]
  · have z : i ∉ B := fun b => e (p b)
    exact iff_of_false (fun b => e (T.toHub_sub _ b)) z

lemma reverse_toHub {h} (a : F.Endpoint h) :
    T.toHub (reverse h) = T.leaves \ T.toHub h := by
  ext i
  by_cases p : i ∈ T.leaves
  · have e := (T.mem_leaves i).mp p
    have z := (F.edge_ne e).symm
    rcases (a _ _ e).1 with b|b <;> simp [toHub,reverse,e,z,b]
  · simp [toHub,(T.mem_leaves i).not.mp p]

end Star

end Family
end Tori
end EquivariantThinning
