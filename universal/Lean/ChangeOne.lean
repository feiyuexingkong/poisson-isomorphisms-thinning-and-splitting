module

public import ReadChild

@[expose] public section

/-! # Changing a child count without modifying the parent count -/
open Set Function Metric MeasureTheory Filter Bornology
open scoped NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Local
open Config Sites Clusters Levels Frames Codes UniversalPoisson.Tree UniversalPoisson.Tree.Forest

variable {d : ℕ} [NeZero d] {r b : ℝ≥0} {μ ν : Measure (Process d)}

variable {U C S T : Set (Space d)} {x y : Process d} {R : ℝ}

structure Contest (R : ℝ) (U C : Set (Space d)) (s t : Space d) : Prop where
  bounded : IsBounded U
  child : C ⊆ U
  inside : ball s 1 ⊆ C
  other : ball t 1 ⊆ U \ C
  remote : closedBall 0 (2*R) ⊆ (ball s 1 ∪ ball t 1)ᶜ

def Clash (R : ℝ) (U C : Set (Space d)) (x y : Process d) : Prop :=
  Match (IsometryEquiv.refl _) (2*R) x y ∧ count U x = count U y ∧ count C x ≠ count C y

def pattern (S T : Set (Space d)) (i j : ℕ) : Set (Process d) :=
  count S ⁻¹' {i} ∩ count T ⁻¹' {j}

variable {s t : Space d} (a : Contest R U C s t)
include a

omit [NeZero d] in
theorem Contest.dis : Disjoint (ball s 1) (ball t 1) :=
  disjoint_left.mpr fun _ h k => (a.other k).2 (a.inside h)

omit [NeZero d] in
theorem Contest.exchange (hx : x ∈ pattern (ball s 1) (ball t 1) 0 1)
    (hy : y ∈ pattern (ball s 1) (ball t 1) 1 0) :
    Clash R U C x (splice (ball s 1 ∪ ball t 1) (y,x)) := by
  let D := ball s 1 ∪ ball t 1
  have sub : D ⊆ U := union_subset (a.inside.trans a.child) (a.other.trans sdiff_subset)
  have out := splice_outside D y x
  have ins := splice_inside D y x
  have sum (z : Process d) : count D z = count (ball s 1) z + count (ball t 1) z := by
    rw [split_count z (a.bounded.subset sub) (show ball s 1 ⊆ D from subset_union_left)]
    have e : D \ ball s 1 = ball t 1 := by
      have f := disjoint_left.mp a.dis
      ext
      simp only [D,Set.mem_sdiff,mem_union]
      grind
    rw [e]
  have k : C \ ball s 1 ⊆ Dᶜ := by
    rintro _ ⟨hz,hn⟩ (b|b)
    · exact hn b
    exact (a.other b).2 hz
  change count (ball s 1) x = 0 ∧ count (ball t 1) x = 1 at hx
  change count (ball s 1) y = 1 ∧ count (ball t 1) y = 0 at hy
  refine ⟨fun z hz => (eq_on out (a.remote (mem_closedBall.mpr hz))).symm,?_,?_⟩
  · rw [split_count x a.bounded sub,split_count _ a.bounded sub,
      count_eq_of_cut ins,count_eq_of_cut (subcut_eq out (show U \ D ⊆ Dᶜ from fun _ h => h.2)),
      sum,sum,hx.1,hx.2,hy.1,hy.2]
  rw [split_count x (a.bounded.subset a.child) a.inside,
    split_count _ (a.bounded.subset a.child) a.inside,
    count_eq_of_cut (subcut_eq ins (show ball s 1 ⊆ D from subset_union_left)),
    count_eq_of_cut (subcut_eq out k),hx.1,hy.1]
  omega

end UniversalPoisson.Local
