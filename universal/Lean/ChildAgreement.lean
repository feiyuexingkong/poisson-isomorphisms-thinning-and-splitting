module

public import OwnerAgreement

@[expose] public section

/-! # Entire sibling sets and their order -/
open Set Function Metric MeasureTheory Filter Bornology
open scoped NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Levels
open Config Sites Clusters

variable {d : ℕ} {r : ℝ≥0} {μ : Measure (Process d)}


variable {w v : State d} {g : Space d ≃ᵢ Space d} {o z : Space d}
    {i j i' j' k : ℕ} {R B : ℝ}

def Children (g : Space d ≃ᵢ Space d) (w v : State d) (k i i' : ℕ) :=
  ∀ j, parent w k j = i → ∃ j', Twin g w v j j' ∧ parent v k j' = i'

theorem Align.children (a : Align g o R w v) (t : Twin g w v i i') (hb : 0 < B)
    (c : Certified (live w (rate d (k+1))) (pt w i) B)
    (h : 2*B + dist (pt w i) o ≤ R) : Children g w v k i i' := by
  intro j e
  have f := a.src.owner_bound hb c (x := pt w j) e
  obtain ⟨j',u⟩ := a.left j (by linarith [dist_triangle (pt w j) (pt w i) o])
  refine ⟨j',u,?_⟩
  unfold parent
  rw [← u.site]
  exact (a.owns t hb c h _).mp e

theorem Children.preserves (p : Children g w v k i i') (iw : Injective w.2)
    (u : Twin g w v j j') (e : parent w k j = i) (f : parent v k j' = i') :
    w.2 '' prior w k j ⊆ v.2 '' prior v k j' := by
  rintro _ ⟨l,⟨hl,r,t⟩,rfl⟩
  obtain ⟨l',a,b⟩ := p l (r.trans e)
  exact ⟨l',⟨(a.live k).mp hl,b.trans f.symm,a.earlier u iw t⟩,a.height.symm⟩

theorem Children.number (p : Children g w v k i i') (q : Children g.symm v w k i' i)
    (iw : Injective w.2) (iv : Injective v.2)
    (u : Twin g w v j j') (e : parent w k j = i) (f : parent v k j' = i') :
    rank w k j = rank v k j' := by
  have eq := Set.Subset.antisymm (p.preserves iw u e f) (q.preserves iv u.symm f e)
  unfold rank
  rw [← ncard_image_of_injective _ iw,eq,ncard_image_of_injective _ iv]

end UniversalPoisson.Levels
