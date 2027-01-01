module

public import MatchedNode
public import WithAbs

@[expose] public section

/-! # Comparing the charts without a common enumeration -/
open Set Function Metric MeasureTheory Filter Bornology
open scoped NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Local
open Config Sites Clusters Levels Frames Codes UniversalPoisson.Tree UniversalPoisson.Tree.Forest

variable {d : ℕ} [NeZero d] {r b : ℝ≥0} {μ ν : Measure (Process d)}

variable {a y z a' y' z' : Process d} {g : Space d ≃ᵢ Space d}
    {t : CodeTable d} {i j k : ℕ} {R : ℝ}
theorem Match.reading (h : Match g (R+50) y y') (m : pt (chart y) i ∈ (centers y).pts)
    (l : dist (pt (chart y) i) 0 ≤ R) (e : g (pt (chart y) i) = pt (chart y') j) :
    (read y).2 i = (read y').2 j := by
  have f := (h.frame m (by linarith)).2
  rw [e] at f
  rw [read_mark,read_mark]
  exact f.symm

theorem Match.pairing (h : Match g (R+50) y y') (m : pt (chart y) i ∈ (centers y).pts)
    (l : dist (pt (chart y) i) 0 ≤ R) (e : g (pt (chart y) i) = pt (chart y') j) :
    Twin g (chart y) (chart y') i j :=
  ⟨e,congrArg (fun u => (pairCode.sample () u).1) (h.reading m l e)⟩

theorem Match.aligned (h : Match g (R+50) y y') (p : AbsStep t a y z)
    (q : AbsStep t a' y' z') : Align g 0 R (chart y) (chart y') := by
  have s : Match g R (centers y) (centers y') := h.sites (by linarith)
  refine ⟨p.reg,q.reg,p.inj,q.inj,?_,?_⟩
  · intro i l
    have m := p.reg.points i
    have u := (s _ l).mp m
    exact ⟨position 0 (centers y') (g (pt (chart y) i)),h.pairing m l (numbered_of_mem 0 u).symm⟩
  intro j l
  obtain ⟨u,e⟩ := g.surjective (pt (chart y') j)
  have f := q.reg.points j
  change pt (chart y') j ∈ (centers y').pts at f
  rw [← e] at f l
  rw [g.isometry.dist_eq] at l
  have m := (s u l).mpr f
  let i := position 0 (centers y) u
  have n : pt (chart y) i = u := numbered_of_mem 0 m
  exact ⟨i,h.pairing (p.reg.points i) (by rwa [n]) (by rw [n,e])⟩

end UniversalPoisson.Local
