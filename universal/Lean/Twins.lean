module

public import RealHierarchy

@[expose] public section

/-! # Local agreement of marked sites independent of enumeration -/
open Set Function Metric MeasureTheory Filter Bornology
open scoped NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Levels
open Config Sites Clusters

variable {d : ℕ} {r : ℝ≥0} {μ : Measure (Process d)}


variable {w v : State d} {g : Space d ≃ᵢ Space d} {o z : Space d}
    {i j i' j' k : ℕ} {R B : ℝ}

structure Twin (g : Space d ≃ᵢ Space d) (w v : State d) (i j : ℕ) : Prop where
  site : g (pt w i) = pt v j
  height : w.2 i = v.2 j

namespace Twin
variable (t : Twin g w v i i')
include t

theorem symm : Twin g.symm v w i' i :=
  ⟨by rw [← t.site,g.symm_apply_apply],t.height.symm⟩

theorem live (k : ℕ) : i ∈ active w k ↔ i' ∈ active v k := by
  change w.2 i < _ ↔ v.2 i' < _
  rw [t.height]

theorem distance (z : Space d) : dist (g z) (pt v i') = dist z (pt w i) := by
  rw [← t.site,g.isometry.dist_eq]

theorem gap (z : Space d) : dist (pt v i') (g z) = dist (pt w i) z := by
  rw [← t.site,g.isometry.dist_eq]

theorem order (u : Twin g w v j j') (iv : Injective v.2)
    (e : key w z i ≤ key w z j) : key v (g z) i' ≤ key v (g z) j' := by
  unfold key at e ⊢
  rw [t.distance,u.distance]
  apply Prod.Lex.le_iff.mpr
  rcases Prod.Lex.le_iff.mp e with a|⟨a,b⟩
  · exact Or.inl a
  refine Or.inr ⟨a,?_⟩
  rcases Prod.Lex.le_iff.mp b with c|⟨c,_⟩
  · exact Prod.Lex.le_iff.mpr (Or.inl (t.height.symm.trans_lt (c.trans_eq u.height)))
  rw [iv (t.height.symm.trans (c.trans u.height))]
  exact le_rfl

theorem earlier (u : Twin g w v j j') (iw : Injective w.2)
    (e : labelKey w i < labelKey w j) : labelKey v i' < labelKey v j' := by
  rcases Prod.Lex.lt_iff.mp e with h|⟨h,l⟩
  · exact Prod.Lex.lt_iff.mpr (Or.inl (t.height.symm.trans_lt (h.trans_eq u.height)))
  exact (l.ne (iw h)).elim
end Twin

structure Align (g : Space d ≃ᵢ Space d) (o : Space d) (R : ℝ) (w v : State d) : Prop where
  src : Regular w
  dst : Regular v
  fst : Injective w.2
  snd : Injective v.2
  left : ∀ i, dist (pt w i) o ≤ R → ∃ j, Twin g w v i j
  right : ∀ j, dist (pt v j) (g o) ≤ R → ∃ i, Twin g w v i j

theorem Align.symm (a : Align g o R w v) : Align g.symm (g o) R v w := by
  refine ⟨a.dst,a.src,a.snd,a.fst,fun j h => (a.right j h).imp fun _ t => t.symm,?_⟩
  intro i h
  rw [g.symm_apply_apply] at h
  exact (a.left i h).imp fun _ t => t.symm

end UniversalPoisson.Levels
