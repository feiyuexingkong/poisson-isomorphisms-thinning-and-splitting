module

public import Readback

@[expose] public section

/-! # Reading any one child in the observed unit ball -/
open Set Function Metric MeasureTheory Filter Bornology
open scoped NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Local
open Config Sites Clusters Levels Frames Codes UniversalPoisson.Tree UniversalPoisson.Tree.Forest

variable {d : ℕ} [NeZero d] {r b : ℝ≥0} {μ ν : Measure (Process d)}

variable {t : CodeTable d} {a y z a' z' : Process d} {i j k : ℕ}
    (h : Recorded t a y z) (h' : Recorded t a' y z')
include h h'

theorem Recorded.same_child (i k j : ℕ) (m : i ∈ active (chart y) (k+1))
    (u : j ∈ active (chart y) k) (p : parent (chart y) k j = i)
    (l : dist (pt (chart y) i) 0 < 1/2)
    (e : cut (ball 0 1) z = cut (ball 0 1) z')
    (c : count (Levels.region (chart y) (k+1) i) a = count (Levels.region (chart y) (k+1) i) a') :
    count (Levels.region (chart y) k j) a = count (Levels.region (chart y) k j) a' := by
  let w := chart y
  let n : nodes w := ⟨(i,k+1),m⟩
  let N := label h.reg n
  have b := h.same_datum h' n l e c
  have f : N ∉ (Levels.cells d).leaves := Nat.succ_ne_zero k
  have r : slot N (rank w k j) = Levels.region w k j := by
    ext x
    change (parent w k (tag w x k) = i ∧ rank w k (tag w x k) = rank w k j) ↔ tag w x k = j
    exact ⟨fun t => h.reg.rank_unique (h.reg.tag_live k x) u (t.1.trans p.symm) t.2,
      fun t => by rw [t]; exact ⟨p,rfl⟩⟩
  change (Levels.cells d).datum (N,cut (area N) a) =
    (Levels.cells d).datum (N,cut (area N) a') at b
  simp only [CellsData.datum,ite_eq_right f,Prod.mk.injEq,true_and] at b
  have q := congrFun b (rank w k j)
  change count (slot N (rank w k j)) (cut (area N) a) =
    count (slot N (rank w k j)) (cut (area N) a') at q
  rwa [cut_count (show slot N (rank w k j) ⊆ area N from inter_subset_left),
    cut_count (show slot N (rank w k j) ⊆ area N from inter_subset_left),r] at q

end UniversalPoisson.Local
