module

public import SitePacking

@[expose] public section

/-! # Infinitely many sites and the unconditional marked decomposition -/
open Set Function Metric MeasureTheory Filter Bornology
open scoped NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Clusters
open Config Sites

variable {d : ℕ} [NeZero d] {r : ℝ≥0} {μ : Measure (Process d)}

theorem find_hit (P : Poisson volume r μ) (hr : 0 < r) {p : ℕ → Space d}
    (sep : ∀ i j, i < j → 100 ≤ dist (p i) (p j)) :
    ∀ᵐ x ∂μ, ∃ i, x ∈ hit (p i) := by
  apply ae_iff.mpr
  refine nonpos_iff_eq_zero.mp (ge_of_tendsto
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (rate_lt P hr))
    (Eventually.of_forall fun n => ?_))
  rw [← packing P sep n]
  exact measure_mono (fun x h i _ b => h ⟨i,b⟩)

def ray (d : ℕ) [NeZero d] (k i : ℕ) : Space d :=
  ((k:ℝ) + 1 + 100 * i) • EuclideanSpace.basisFun (Fin d) ℝ 0

theorem ray_sep (d : ℕ) [NeZero d] (k i j : ℕ) (h : i < j) :
    100 ≤ dist (ray d k i) (ray d k j) := by
  rw [dist_eq_norm,ray,ray,← sub_smul,norm_smul,Real.norm_eq_abs,
    (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.norm_eq_one,mul_one]
  have a : (i:ℝ) + 1 ≤ j := by exact_mod_cast h
  apply le_trans _ (neg_le_abs _)
  linarith

theorem ray_away (d : ℕ) [NeZero d] (k i : ℕ) :
    (k:ℝ) + 1 ≤ dist (ray d k i) 0 := by
  rw [dist_zero_right,ray,norm_smul,Real.norm_eq_abs,
    (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.norm_eq_one,mul_one]
  exact (le_add_of_nonneg_right (by positivity : 0 ≤ 100 * (i:ℝ))).trans (le_abs_self _)

theorem plentiful (P : Poisson volume r μ) (hr : 0 < r) :
    ∀ᵐ x ∂μ, x ∈ (realized d).plentiful := by
  filter_upwards [ae_all_iff.mpr (fun k => find_hit P hr (ray_sep d k))] with x hx
  intro hfin
  obtain ⟨R,hR⟩ := (isBounded_iff_subset_closedBall (0 : Space d)).mp
    (show ((realized d).active x).pts.Finite from hfin).isBounded
  obtain ⟨k,hk⟩ := exists_nat_gt R
  obtain ⟨i,c,hc,t⟩ := hx k
  linarith [mem_closedBall.mp (hR hc),ray_away d k i,dist_triangle (ray d k i) c 0,
    dist_comm c (ray d k i)]

theorem site_decomposition (P : Poisson volume r μ) (hr : 0 < r) :
    IsoAt μ ((μ.map (realized d).describe).prod (Tree.Forest.seeds ℕ))
      (euclideanSlots d).display :=
  slots_iso P (plentiful P hr)

end UniversalPoisson.Clusters
