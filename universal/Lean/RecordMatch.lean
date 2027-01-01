module

public import ChartMatch

@[expose] public section

/-! # The entire stored record is preserved under finite comparison -/
open Set Function Metric MeasureTheory Filter Bornology
open scoped NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Local
open Config Sites Clusters Levels Frames Codes UniversalPoisson.Tree UniversalPoisson.Tree.Forest

variable {d : ℕ} [NeZero d] {r b : ℝ≥0} {μ ν : Measure (Process d)}

variable {a y z a' y' z' : Process d} {g : Space d ≃ᵢ Space d}
    {t : CodeTable d} {i j k : ℕ} {R : ℝ}
variable (p : AbsStep t a y z) (q : AbsStep t a' y' z')
    (h : Match g (R+50) y y') (m : Match g (R+50) a a')
include p q h m

theorem AbsStep.one (u : Twin g (chart y) (chart y') i j)
    (l : dist (pt (chart y) i) 0 ≤ R)
    (enc : i ∈ active (chart y) k → Enclosed (chart y) R k i) :
    record t (chart y',a',noise y') (j,k) = record t (chart y,a,noise y) (i,k) := by
  have f := h.reading (p.reg.points i) l u.site
  have s : noise y' (j,k) = noise y (i,k) :=
    congrArg (fun a => arrayCode.sample () (pairCode.sample () a).2 k) f.symm
  change (Levels.cells d).onActive (nodes (chart y')) (t (chart y')) (a',noise y') (j,k) =
    (Levels.cells d).onActive (nodes (chart y)) (t (chart y)) (a,noise y) (i,k)
  unfold CellsData.onActive
  by_cases r : (i,k) ∈ nodes (chart y)
  · have r' : (j,k) ∈ nodes (chart y') := (u.live k).mp r
    rw [ite_eq_left r',ite_eq_left r]
    have w := (h.aligned p q).cell u (enc r)
    have v := w.congruent p.reg q.reg r r' u (h.frame (p.reg.points i) (by linarith)).1
    have e := m.moving (A := area (label p.reg ⟨(i,k),r⟩))
      (B := area (label q.reg ⟨(j,k),r'⟩))
      (fun x hx => mem_closedBall.mpr ((w.bound x hx).trans (by linarith))) v.window
    have ea : t (chart y) (i,k) = label p.reg ⟨(i,k),r⟩ := p.actual ⟨(i,k),r⟩
    have eb : t (chart y') (j,k) = label q.reg ⟨(j,k),r'⟩ := q.actual ⟨(j,k),r'⟩
    dsimp only
    rw [ea,eb,s]
    exact v.put a a' e _
  have r' : (j,k) ∉ nodes (chart y') := fun n => r ((u.live k).mpr n)
  rw [ite_eq_right r',ite_eq_right r]
  exact s

theorem AbsStep.entire (u : Twin g (chart y) (chart y') i j)
    (l : dist (pt (chart y) i) 0 ≤ R)
    (enc : ∀ k, i ∈ active (chart y) k → Enclosed (chart y) R k i) :
    mark z' (pt (chart y') j) = mark z (pt (chart y) i) := by
  rw [p.stored,q.stored]
  have e : (fun k => record t (chart y',a',noise y') (j,k)) =
      (fun k => record t (chart y,a,noise y) (i,k)) :=
    funext fun k => AbsStep.one p q h m u l (enc k)
  dsimp only [hide]
  rw [u.height,e]

end UniversalPoisson.Local
