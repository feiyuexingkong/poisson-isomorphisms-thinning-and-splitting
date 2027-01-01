module

public import CommonFinitary
public import TreeCost

@[expose] public section

/-! # A quantitative window on the conull representation -/
open Set Function Metric MeasureTheory Filter Bornology
open scoped NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Local
open Config Sites Clusters Levels Frames Codes UniversalPoisson.Tree UniversalPoisson.Tree.Forest

variable {d : ℕ} [NeZero d] {r b : ℝ≥0} {μ ν : Measure (Process d)}

variable {x a y z x' a' y' z' : Process d} {t : CodeTable d}
    {g : Space d ≃ᵢ Space d} {R : ℝ} {K : ℕ}

def failedSource (d : ℕ) (R : ℝ) : Set (State d) := gapAt 0 (100*R) R 1

theorem sourceTest (p : Rich x)
    (u : read x ∉ failedSource d R) :
    ∀ z : Space d, dist z 0 ≤ 100*R → ∃ i ∈ (centers x).pts, dist z i < 2*R := by
  intro z hz
  obtain ⟨i,_,e⟩ := goodAt u z hz
  exact ⟨_,(numbered_good 0 (x := centers x) p.1 i).1,e⟩

variable [IsProbabilityMeasure ν]

theorem ProductStep.both (Q : Poisson volume b ν) (p : ProductStep ν x a y)
    (q : ProductStep ν x' a' y') (l : 1 ≤ R)
    (u : read x ∉ failedSource d R) (m : Match g (200*R) x x') :
    Match g (20*R+50) a a' ∧ Match g (20*R+50) y y' := by
  have f := sourceTest p.ample u
  apply ProductStep.inside_ball Q p q m (T := 75*R) (by linarith) (by linarith)
  · intro z hz
    obtain ⟨i,hi,e⟩ := f z (by linarith)
    exact ⟨i,hi,by linarith⟩
  intro c _ hc
  exact ⟨2*R,by linarith,fun z hz => f z (by linarith [dist_triangle z c 0]),by linarith⟩

theorem quantitative (Q : Poisson volume b ν) (p : ProductStep ν x a y)
    {F : Process d → Process d} (s : AbsStep t a y (F x))
    (u : read x ∉ failedSource d (4^K)) (v : chart y ∉ missed d K) :
    localOn {x | Ready ν t x (F x)} F x (200*4^K) 1 := by
  rintro x' ⟨a',y',q,s'⟩ e
  have h := tested s.reg v
  have m : Match (IsometryEquiv.refl _) (200*4^K) x x' := by
    intro z hz
    apply eq_on e.symm
    rw [mem_closedBall]
    push_cast
    exact hz
  obtain ⟨l,o⟩ := ProductStep.both Q p q (one_le_pow₀ (by norm_num)) u m
  have j := AbsStep.locality s s' o l h
  exact eq_cut fun z hz => (j z (by simpa using mem_closedBall.mp hz)).symm

end UniversalPoisson.Local
