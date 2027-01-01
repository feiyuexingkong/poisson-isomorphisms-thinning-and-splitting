module

public import TreeMatch
public import NodeSymmetry

@[expose] public section

/-! # An isometric identification of actual cells, slots and coordinates -/
open Set Function Metric MeasureTheory Filter Bornology
open scoped NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Levels
open Config Sites Clusters

variable {d : ℕ} {r : ℝ≥0} {μ : Measure (Process d)}


variable {w v : State d} {g : Space d ≃ᵢ Space d} {o z : Space d}
    {i j i' j' k : ℕ} {R B : ℝ}

theorem CellMatch.region_eq (s : CellMatch g w v R k i i') :
    g ⁻¹' region v k i' = region w k i := Set.ext fun z => (s.membership z).symm

theorem CellMatch.congruent [NeZero d] (s : CellMatch g w v R k i i')
    (p : Regular w) (q : Regular v) (m : i ∈ active w k) (n : i' ∈ active v k)
    (u : Twin g w v i i')
    (h : (attached (v.1.2.1,g (pt w i))).val =
      Frames.linear g ∘ (attached (w.1.2.1,pt w i)).val) :
    Congruent (label p ⟨(i,k),m⟩) (label q ⟨(i',k),n⟩) g := by
  refine ⟨?_,rfl,s.region_eq,?_⟩
  · intro z
    change Frames.coords (pt v i') (attached (v.1.2.1,pt v i')) (g z) =
      Frames.coords (pt w i) (attached (w.1.2.1,pt w i)) z
    rw [← u.site,Frames.coords_cov g h]
  intro j
  ext z
  change (tag v (g z) k = i' ∧ (if k = 0 then 0 else
    rank v (k-1) (tag v (g z) (k-1))) = j) ↔ (tag w z k = i ∧
    (if k = 0 then 0 else rank w (k-1) (tag w z (k-1))) = j)
  rw [← s.membership z]
  exact and_congr_right fun hz => by
    by_cases l : k = 0
    · rw [ite_eq_left l,ite_eq_left l]
    rw [ite_eq_right l,ite_eq_right l,s.labels z hz l]

end UniversalPoisson.Levels
