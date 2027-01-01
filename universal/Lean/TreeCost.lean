module

public import Missed

@[expose] public section

/-! # Multiscale success certifies every actual descendant -/
open Set Function Metric MeasureTheory Filter Bornology
open scoped NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Levels
open Config Sites Clusters

variable {d : ℕ} {r : ℝ≥0} {μ : Measure (Process d)}


open Codes Tree.Forest

variable {w v : State d} {g : Space d ≃ᵢ Space d} {o z : Space d}
    {i j i' j' k : ℕ} {R B : ℝ}

theorem enclosed_tree (u : Regular w) (hR : 0 < R)
    (s : ∀ l ≤ k, Covers w (rate d (k-l)) (100*R) (2*width R l))
    (n l : ℕ) (e : n+l = k)
    (h : dist (pt w i) 0 + 4*width R l ≤ 6*R) :
    Enclosed w (20*R) n i := by
  induction n generalizing i l with
  | zero =>
    have c : Covers w (rate d 0) (100*R) (2*width R l) := by
      simpa only [show k-l = 0 by omega] using s l (by omega)
    exact ⟨2*width R l,by linarith [width_pos l hR],certifies c le_rfl
      (by linarith [width_pos l hR]),by linarith⟩
  | succ n ih =>
    have c : Covers w (rate d (n+1)) (100*R) (2*width R l) := by
      simpa only [show k-l = n+1 by omega] using s l (by omega)
    have a := width_pos l hR
    have b : Certified (live w (rate d (n+1))) (pt w i) (2*width R l) :=
      certifies c le_rfl (by linarith)
    refine ⟨⟨2*width R l,by positivity,b,by linarith⟩,fun j p _ => ?_⟩
    have f := u.owner_bound (by positivity) b (x := pt w j) p
    apply ih (l+1) (by omega)
    rw [width_down]
    linarith [dist_triangle (pt w j) (pt w i) 0]

theorem tested (u : Regular w) {K : ℕ} (h : w ∉ missed d K) :
    Checks w 1 (20*4^K) := by
  have l : 1 ≤ (4:ℝ)^K := one_le_pow₀ (by norm_num)
  refine ⟨by linarith,?_⟩
  intro i hi k hk
  have reach : w ∈ awake d (rate d k) := awake_iff.mpr ⟨i,by linarith,hk⟩
  have t : k ≤ K := by
    by_contra! no
    exact h (Or.inl (awake_iff.mpr ⟨i,by linarith,active_mono no hk⟩))
  refine enclosed_tree u (by positivity) (k := k) ?_ k 0 rfl ?_
  · intro j hj
    apply goodAt
    intro e
    exact h (Or.inr (mem_iUnion.mpr ⟨k,mem_iUnion.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le t),mem_iUnion.mpr
        ⟨j,mem_iUnion.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj),reach,e⟩⟩⟩⟩))
  rw [width,pow_zero,div_one]
  linarith

end UniversalPoisson.Levels
