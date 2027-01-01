module

public import TreeWindow

@[expose] public section

/-! # Geometric comparison of the entire hierarchy in a finite window -/
open Set Function Metric MeasureTheory Filter Bornology
open scoped NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Levels
open Config Sites Clusters

variable {d : ℕ} {r : ℝ≥0} {μ : Measure (Process d)}


variable {w v : State d} {g : Space d ≃ᵢ Space d} {o z : Space d}
    {i j i' j' k : ℕ} {R B : ℝ}

structure CellMatch (g : Space d ≃ᵢ Space d) (w v : State d) (R : ℝ) (k i i' : ℕ) :
    Prop where
  membership : ∀ z, tag w z k = i ↔ tag v (g z) k = i'
  bound : ∀ z, tag w z k = i → dist z 0 ≤ R
  labels : ∀ z, tag w z k = i → k ≠ 0 →
    rank w (k-1) (tag w z (k-1)) = rank v (k-1) (tag v (g z) (k-1))

theorem Align.cell (a : Align g 0 R w v) (t : Twin g w v i i')
    (e : Enclosed w R k i) : CellMatch g w v R k i i' := by
  induction k generalizing i i' with
  | zero =>
    obtain ⟨B,hb,c,l⟩ := e
    refine ⟨a.owns t hb c l,?_,fun _ _ n => (n rfl).elim⟩
    intro z hz
    have h := a.src.owner_bound hb c (x := z) hz
    linarith [dist_triangle z (pt w i) 0]
  | succ k ih =>
    obtain ⟨⟨B,hb,c,l⟩,f⟩ := e
    have p := a.children t hb c l
    have q := a.symm.children t.symm hb (a.certificate t c l) (by rwa [t.gap])
    have part (z : Space d) (hz : tag w z (k+1) = i) :
        tag v (g z) (k+1) = i' ∧ dist z 0 ≤ R ∧
        rank w k (tag w z k) = rank v k (tag v (g z) k) := by
      obtain ⟨j,u,r⟩ := p (tag w z k) hz
      have sub := ih u (f _ hz (a.src.tag_live k z))
      have wj := (sub.membership z).mp rfl
      rw [tag,wj]
      exact ⟨r,sub.bound z rfl,p.number q a.fst a.snd u hz r⟩
    refine ⟨fun z => ⟨fun h => (part z h).1,?_⟩,
      fun z h => (part z h).2.1,fun z h _ => (part z h).2.2⟩
    intro h
    obtain ⟨j,u,r⟩ := q (tag v (g z) k) h
    have vj : Twin g w v j (tag v (g z) k) := u.symm
    have sub := ih vj (f j r ((vj.live k).mpr (a.dst.tag_live k _)))
    rw [tag,(sub.membership z).mpr rfl]
    exact r

end UniversalPoisson.Levels
