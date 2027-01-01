module

public import StarProfile
public import Profile
public import OscillationRadii

@[expose] public section

/-!
# The leading term in the fixed-mass reduction
-/
open MeasureTheory Set Filter IIDCloud
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Tori
open TV Counts

namespace StarData

variable {K : Type*} [Fintype K] (D : StarData K)

open scoped Topology

def normalized (x : ℝ) :=
  best D.model.law D.model.G (pois x) (pois (U x)) / pois x 2

lemma normalized_bound (a : D.a = 4/9) (b : D.B = 2/9) {x : ℝ}
    (p : 0 < x) (h : x ≤ 1) :
    |D.normalized x - D.epsilon * (1/9 + D.epsilon)| ≤ 9*x := by
  rw [← D.profile a b]
  simpa only [one_mul,normalized] using
    profile_uniform D.model.law D.model.G p h zero_le_one le_rfl

theorem normalized_limit (a : D.a = 4/9) (b : D.B = 2/9) :
    Tendsto D.normalized (𝓝[>] 0) (𝓝 (D.epsilon * (1/9 + D.epsilon))) := by
  refine Metric.tendsto_nhds.mpr fun r p => ?_
  filter_upwards [right_small (lt_min zero_lt_one (show 0 < r/9 by positivity))] with x hx
  rw [Real.dist_eq]
  exact (D.normalized_bound a b hx.1 (lt_min_iff.mp hx.2).1.le).trans_lt
    (by linarith only [(lt_min_iff.mp hx.2).2])

theorem two_limit (e : ℝ) (l : 0 < e) (h : e < 1/9) :
    Tendsto (two e l h).normalized (𝓝[>] 0) (𝓝 (e * (1/9 + e))) := by
  have b : (two e l h).B = 2/9 := by
    simp [B,Fin.sum_univ_two,two]
    ring
  simpa only [two_discrepancy] using (two e l h).normalized_limit rfl b

end StarData
end Tori
end EquivariantThinning
