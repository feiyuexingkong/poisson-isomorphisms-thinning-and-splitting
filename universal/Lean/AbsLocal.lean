module

public import CheckingLevels
public import RecordMatch

@[expose] public section

/-! # Locality of the absorption map -/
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

theorem AbsStep.locality {B : ℝ} (c : Checks (chart y) B R) : Match g B z z' := by
  apply p.toRewrite.matched q.toRewrite (h.shrink (by linarith [c.1]))
  intro x hx l
  let i := position 0 (centers y) x
  have e : pt (chart y) i = x := numbered_of_mem 0 hx
  have s : dist (pt (chart y) i) 0 ≤ B+1 := by rwa [e]
  have a := s.trans c.1
  obtain ⟨j,u⟩ := (h.aligned p q).left i a
  rw [← e,u.site]
  exact AbsStep.entire p q h m u a (c.2 i s)

end UniversalPoisson.Local
