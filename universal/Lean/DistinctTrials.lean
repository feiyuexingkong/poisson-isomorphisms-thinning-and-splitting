module

public import TwoZones

@[expose] public section

/-! # Different choices of the two remote children are disjoint -/
open Set Function Metric MeasureTheory Filter Bornology
open scoped NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Levels
open Config Sites Clusters

variable {d : ℕ} {r : ℝ≥0} {μ : Measure (Process d)}


open Codes Tree.Forest

variable {w v : State d} {g : Space d ≃ᵢ Space d} {o z : Space d}
    {i j i' j' k : ℕ} {R B : ℝ}

variable {p q : Space d}

theorem causes (u : Regular w) (z : Zones R p q) (a : w ∈ pointCase R p q k) :
    w ∈ threat d R := by
  obtain ⟨i,j,h,bi,bj,bh,m,s,t,f⟩ := a
  have hj := place z.first z.size bj
  have hh := place z.second z.size bh
  have n : j ≠ h := ne_of_apply_ne _ (apart z.spaced bj bh)
  have v (l : ℕ) (e : dist (pt w l) 0 ≤ 5*R) : parent w k l = i := by
    let y := owner (k+1) w (pt w l)
    have g : Wins (k+1) w (pt w l) y := u.owns _ _
    have c := key_distance (g.2 i m)
    have b : dist (pt w y) 0 ≤ 12*R := by
      linarith [dist_triangle (pt w y) (pt w l) 0,dist_comm (pt w y) (pt w l),
        dist_triangle (pt w l) 0 (pt w i),dist_comm 0 (pt w i),z.size]
    have r : w.2 y < rate d (k+1) := g.1
    rcases f y b (active_mono (Nat.le_succ k) g.1) with a|a|a
    · exact a
    · rw [a] at r
      exact (r.not_ge s.1).elim
    rw [a] at r
    exact (r.not_ge t.1).elim
  exact ⟨k,i,j,h,bi,m,s.2,t.2,n,v j hj.2,v h hh.2,hj.1,hh.1⟩

theorem different_trials {p' q' : Space d} (z : Zones R p q)
    (h : 100 ≤ dist p q') (r : 100 ≤ dist q p')
    (n : 100 ≤ dist p p' ∨ 100 ≤ dist q q') :
    Disjoint (pointCase R p q k) (pointCase R p' q' k) := by
  apply disjoint_left.mpr
  rintro w ⟨a,b,c,_,bp,cq,m,s,t,_⟩ ⟨i,j,l,_,jp,lq,o,_,_,f⟩
  have x : b ≠ i := by
    intro e
    rw [← e] at o
    exact (not_lt_of_ge s.1) o
  have y : c ≠ i := by
    intro e
    rw [← e] at o
    exact (not_lt_of_ge t.1) o
  rcases n with n|n
  · have d := f b (by linarith [(place z.first z.size bp).2,z.size]) s.2
    exact d.elim x (fun r => r.elim (ne_of_apply_ne _ (apart n bp jp))
      (ne_of_apply_ne _ (apart h bp lq)))
  have d := f c (by linarith [(place z.second z.size cq).2,z.size]) t.2
  exact d.elim y (fun m => m.elim (ne_of_apply_ne _ (apart r cq jp))
    (ne_of_apply_ne _ (apart n cq lq)))

end UniversalPoisson.Levels
