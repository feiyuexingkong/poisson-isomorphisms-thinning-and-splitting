module

public import Detailed

@[expose] public section

/-! # Equal local outputs reveal the same complete allocation given the count -/
open Set Function Metric MeasureTheory Filter Bornology
open scoped NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Local
open Config Sites Clusters Levels Frames Codes UniversalPoisson.Tree UniversalPoisson.Tree.Forest

variable {d : ℕ} [NeZero d] {r b : ℝ≥0} {μ ν : Measure (Process d)}

variable {t : CodeTable d} {a y z a' z' : Process d} {i j k : ℕ}
    (h : Recorded t a y z) (h' : Recorded t a' y z')
include h h'

theorem Recorded.same_mark (c : Space d) (m : c ∈ (centers y).pts) (l : dist c 0 < 1/2)
    (e : cut (ball 0 1) z = cut (ball 0 1) z') : mark z c = mark z' c := by
  have a : c ∈ (centers z).pts := by rwa [h.equal]
  have u : c ∈ (centers z').pts := by rwa [h'.equal]
  have p := (realized d).holder_occupied a
  let v := (realized d).holder (z,c)
  have j : v ∈ inner c := p.2.1
  have b := (eq_on e (show v ∈ ball 0 1 by
    rw [mem_ball]
    linarith [mem_ball.mp j,dist_triangle v c 0])).mp ((rule d).occupant_mem p)
  have eq : v = (realized d).holder (z',c) := by
    have t : v ∈ z'.pts ∩ Sites.guard c := ⟨b,small j⟩
    rw [((realized d).holder_occupied u).2.2] at t
    exact t
  change (codec d).encode (core z,c) v = (codec d).encode (core z',c) _
  rw [eq,h.skel,h'.skel]

theorem Recorded.same_letter (i k : ℕ) (l : dist (pt (chart y) i) 0 < 1/2)
    (e : cut (ball 0 1) z = cut (ball 0 1) z') : noise z (i,k) = noise z' (i,k) := by
  have b : (read z).2 i = (read z').2 i := by
    rw [read_mark,read_mark,h.equal,h'.equal]
    exact h.same_mark h' _ (h.reg.points i) l e
  exact congrArg (fun u => arrayCode.sample () (pairCode.sample () u).2 k) b

theorem Recorded.same_datum (n : nodes (chart y)) (l : dist (pt (chart y) n.val.1) 0 < 1/2)
    (e : cut (ball 0 1) z = cut (ball 0 1) z')
    (c : count (area (label h.reg n)) a = count (area (label h.reg n)) a') :
    let N := label h.reg n
    (Levels.cells d).datum (N,cut (area N) a) =
      (Levels.cells d).datum (N,cut (area N) a') := by
  have eq := h.same_letter h' n.val.1 n.val.2 l e
  rw [h.letters,h'.letters] at eq
  change record t (chart y,a,noise y) n.val = record t (chart y,a',noise y) n.val at eq
  unfold record CellsData.onActive at eq
  dsimp only at eq
  rw [ite_eq_left n.property,ite_eq_left n.property] at eq
  have b := h.known n.val
  have f := h'.known n.val
  dsimp only [decodes] at b f
  rw [eq,h.actual n,c] at b
  rw [h.actual n] at f
  exact b.symm.trans f

end UniversalPoisson.Local
