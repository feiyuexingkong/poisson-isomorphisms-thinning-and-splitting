module

public import DistinctTrials

@[expose] public section

/-! # The marked trial conditional on the public geometry -/
open Set Function Metric MeasureTheory Filter Bornology
open scoped NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Levels
open Config Sites Clusters

variable {d : ℕ} {r : ℝ≥0} {μ : Measure (Process d)}


open Codes Tree.Forest

variable {w v : State d} {g : Space d ≃ᵢ Space d} {o z : Space d}
    {i j i' j' k : ℕ} {R B : ℝ}

variable [NeZero d] {p q : Space d}

theorem zone_cost (u : Regular w) (z : Zones R p q)
    (low : (13*R)^d * rate d k ≤ 1/2)
    (m : dist (pt w i) 0 < 1/2) (a : dist (pt w j) p < 1/2) (b : dist (pt w j') q < 1/2) :
    ENNReal.ofReal ((rate d (k+1))^3/2) ≤ seeds ℕ (Prod.mk w.1 ⁻¹' pointCase R p q k) := by
  let S := (u.limited (isBounded_closedBall (x := 0) (r := 12*R))).toFinset
  let D := S \ {i,j,j'}
  have e (n : ℕ) : n ∈ S ↔ dist (pt w n) 0 ≤ 12*R := by simp [S]
  have c : (D.card:ℝ) ≤ (13*R)^d :=
    crowd u D (by linarith [z.size]) (fun l hl => (e l).mp (Finset.mem_sdiff.mp hl).1)
  have f : 2 * rate d (k+1) ≤ rate d k := by
    rw [rate_eq,rate_eq,pow_succ]
    have L : 2 ≤ factor d := two_factor d
    have A : 0 < factor d := by linarith
    field_simp
    exact L
  have l : i ≠ j := ne_of_apply_ne _ (apart (by linarith [dist_comm p 0,z.first.1,z.size]) m a)
  have r : i ≠ j' := ne_of_apply_ne _ (apart (by linarith [dist_comm q 0,z.second.1,z.size]) m b)
  have t : j ≠ j' := ne_of_apply_ne _ (apart z.spaced a b)
  refine le_trans (ticket_cost D (by simp [D]) (by simp [D]) (by simp [D])
    l r t (rate_pos d _) f (rate_le d _)
    ((mul_le_mul_of_nonneg_right c (rate_pos d k).le).trans low)) (measure_mono ?_)
  rintro v ⟨h,ui,uj,g⟩
  refine ⟨i,j,j',m,a,b,h,ui,uj,fun n hn hk => ?_⟩
  by_contra no
  have dn : n ∈ D := Finset.mem_sdiff.mpr ⟨(e n).mpr hn,by simpa using no⟩
  exact (g n dn).not_gt hk

end UniversalPoisson.Levels
