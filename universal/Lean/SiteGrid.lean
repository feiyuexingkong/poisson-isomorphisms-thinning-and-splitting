module

public import RetainedSites

@[expose] public section

/-! # An explicit Euclidean packing for the retained-site estimate -/
open Set Function Metric MeasureTheory Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Clusters

variable {d m : ℕ}

def grid (a : Fin d → Fin m) : Space d :=
  WithLp.toLp 2 (fun j => 100 * ((a j).val:ℝ))

theorem grid_sep {a b : Fin d → Fin m} (ne : a ≠ b) : 100 ≤ dist (grid a) (grid b) := by
  obtain ⟨i,h⟩ := not_forall.mp (mt funext ne)
  rw [dist_eq_norm]
  apply le_trans _ (PiLp.norm_apply_le _ i)
  rw [PiLp.sub_apply,grid,grid,WithLp.ofLp_toLp,WithLp.ofLp_toLp,Real.norm_eq_abs]
  rcases lt_or_gt_of_ne h with l|l
  · have e : ((a i).val : ℝ) + 1 ≤ (b i).val := by exact_mod_cast l
    apply le_trans _ (neg_le_abs _)
    linarith
  · have e : ((b i).val : ℝ) + 1 ≤ (a i).val := by exact_mod_cast l
    apply le_trans _ (le_abs_self _)
    linarith

theorem grid_bound (a : Fin d → Fin m) : ‖grid a‖ ≤ (100 : ℝ) * d * m := by
  rw [EuclideanSpace.norm_eq,Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  apply le_trans (b := ∑ _ : Fin d, (100 * (m:ℝ))^2)
  · apply Finset.sum_le_sum
    intro i _
    rw [grid,WithLp.ofLp_toLp,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (by positivity) (by gcongr; exact (a i).isLt.le) _
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have t : d ≤ d ^ 2 := by exact Nat.le_self_pow (by decide) _
  have u : (d:ℝ) ≤ (d:ℝ)^2 := by exact_mod_cast t
  convert mul_le_mul_of_nonneg_right u (sq_nonneg (100 * (m:ℝ))) using 1
  ring

def block (m d : ℕ) : Fin (m^d) ≃ (Fin d → Fin m) :=
  (Fintype.equivFinOfCardEq (by simp)).symm

theorem grid_packing (d : ℕ) [NeZero d] (m : ℕ) (o : Space d) :
    ∃ p : ℕ → Space d, (∀ i j, i < j → 100 ≤ dist (p i) (p j)) ∧
      ∀ i < m^d, dist (p i) o ≤ (100:ℝ) * d * m := by
  let k := 100*d*m + 100
  let f (i : ℕ) : Space d :=
    if h : i < m^d then grid (block m d ⟨i,h⟩) else ray d k i
  refine ⟨fun i => o + f i,?_,?_⟩
  · intro i j ij
    rw [dist_add_left]
    unfold f
    split_ifs with h g g
    · exact grid_sep ((block m d).injective.ne (fun e => ij.ne (congrArg Fin.val e)))
    · have a : (100:ℝ) * d * m + 100 + 1 ≤ dist (ray d k j) 0 := by
        simpa [k] using ray_away d k j
      let u := grid (block m d ⟨i,h⟩)
      have b : dist u 0 ≤ (100:ℝ) * d * m := by rw [dist_zero_right]; exact grid_bound _
      change 100 ≤ dist u (ray d k j)
      linarith [dist_triangle (ray d k j) u 0, dist_comm u (ray d k j)]
    · omega
    · exact ray_sep d k i j ij
  · intro i hi
    rw [dist_eq_norm,add_sub_cancel_left]
    simp only [f,dite_eq_left hi]
    exact grid_bound _

end UniversalPoisson.Clusters
