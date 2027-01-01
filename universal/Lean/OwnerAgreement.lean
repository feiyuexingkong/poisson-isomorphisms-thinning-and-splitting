module

public import Twins

@[expose] public section

/-! # Transferring certified ownership including every distance tie -/
open Set Function Metric MeasureTheory Filter Bornology
open scoped NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Levels
open Config Sites Clusters

variable {d : ℕ} {r : ℝ≥0} {μ : Measure (Process d)}


variable {w v : State d} {g : Space d ≃ᵢ Space d} {o z : Space d}
    {i j i' j' k : ℕ} {R B : ℝ}

namespace Align
variable (a : Align g o R w v) (t : Twin g w v i i') (hb : 0 < B)
    (c : Certified (live w (rate d k)) (pt w i) B)
    (h : 2*B + dist (pt w i) o ≤ R)
include a t c h

theorem certificate : Certified (live v (rate d k)) (pt v i') B := by
  intro y hy
  obtain ⟨z,rfl⟩ := g.surjective y
  rw [t.distance] at hy
  obtain ⟨_,⟨j,hj,rfl⟩,l⟩ := c z hy
  obtain ⟨j',u⟩ := a.left j (by
    linarith [dist_triangle (pt w j) z (pt w i),dist_comm z (pt w j),
      dist_triangle (pt w j) (pt w i) o])
  exact ⟨_,⟨j',(u.live k).mp hj,rfl⟩,by rwa [u.distance]⟩

include hb

theorem transfer (e : owner k w z = i) : owner k v (g z) = i' := by
  have f := a.src.owner_bound hb c e
  have q : Wins k w z i := e ▸ a.src.owns k z
  let j' := owner k v (g z)
  have p : Wins k v (g z) j' := a.dst.owns k (g z)
  have u := (t.live k).mp q.1
  have b := key_distance (p.2 _ u)
  rw [t.distance] at b
  have l : dist (pt v j') (g o) ≤ R := by
    have r := dist_triangle (pt v j') (g z) (g o)
    rw [g.isometry.dist_eq,dist_comm (pt v j') (g z)] at r
    linarith [dist_triangle z (pt w i) o]
  obtain ⟨j,hj⟩ := a.right j' l
  have e' := t.order hj a.snd (q.2 j ((hj.live k).mpr p.1))
  exact congrArg (fun p : ℝ ×ₗ ℝ ×ₗ ℕ => (ofLex (ofLex p).2).2)
    (le_antisymm (p.2 _ u) e')

theorem owns (z : Space d) : owner k w z = i ↔ owner k v (g z) = i' := by
  refine ⟨transfer a t hb c h,fun e => ?_⟩
  have b := a.symm.transfer t.symm hb (a.certificate t c h) (by rwa [t.gap]) e
  rwa [g.symm_apply_apply] at b

end Align

end UniversalPoisson.Levels
