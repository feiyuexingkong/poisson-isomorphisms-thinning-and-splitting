module

public import WordLength

@[expose] public section

/-!
# A compatible proper left-invariant metric without an external metrization assumption
-/

open Set Function Filter TopologicalSpace
open scoped Pointwise Topology

noncomputable section
namespace Homogeneous
namespace Struble

variable {G : Type*} [Group G]

variable [TopologicalSpace G]
namespace Basis

variable (P : Basis G)


variable [IsTopologicalGroup G] [T2Space G]

omit [T2Space G] in
lemma inside {U : Set G} {x : G} (h : U ∈ 𝓝 x) :
    ∃ ε > 0, ∀ y, P.d x y < ε → y ∈ U := by
  have m : (fun y => x * y) ⁻¹' U ∈ 𝓝 (1:G) := by
    apply (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds
    simpa using h
  obtain ⟨i,hi⟩ := P.shrink _ m
  refine ⟨2^(i-1),by positivity,fun y e => ?_⟩
  have a := P.near e
  rw [sub_add_cancel] at a
  have b := hi a
  simpa only [mem_preimage,mul_inv_cancel_left] using b

omit [T2Space G] in
lemma contains (x : G) {ε : ℝ} (h : 0 < ε) :
    {y | P.d x y < ε} ∈ 𝓝 x := by
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one h (show (2:ℝ)⁻¹ < 1 by norm_num)
  have ne : (2:ℝ)^(-(n:ℤ)) < ε := by simpa [zpow_neg] using hn
  have k : (fun y => x⁻¹*y) ⁻¹' (P.disks (-(n:ℤ))).carrier ∈ 𝓝 x := by
    apply (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds
    simpa using (P.disks (-(n:ℤ))).near
  exact mem_of_superset k fun _ e => (P.short e).trans_lt ne

omit [T2Space G] in
theorem compatible (U : Set G) :
    IsOpen U ↔ ∀ x ∈ U, ∃ ε > 0, ∀ y, P.d x y < ε → y ∈ U := by
  refine ⟨fun o _ h => P.inside (o.mem_nhds h),fun h => isOpen_iff_mem_nhds.mpr ?_⟩
  intro x hx
  obtain ⟨_,a,b⟩ := h x hx
  exact mem_of_superset (P.contains x a) fun y => b y

theorem separates (x y : G) (h : P.d x y = 0) : x = y := by
  by_contra u
  obtain ⟨_,e,k⟩ := P.inside (isClosed_singleton.isOpen_compl.mem_nhds
    (show x ∈ ({y} : Set G)ᶜ from u))
  exact k y (h.trans_lt e) rfl

@[instance_reducible] def metric : MetricSpace G := MetricSpace.ofDistTopology P.d P.ds P.dc P.dt
  P.compatible P.separates

theorem invariant : letI := P.metric; IsIsometricSMul G G := by
  let := P.metric
  exact ⟨fun g => isometry_iff_dist_eq.mpr (P.dl g)⟩

theorem proper : letI := P.metric; ProperSpace G := by
  let := P.metric
  constructor
  intro x r
  obtain ⟨n,h⟩ := pow_unbounded_of_one_lt r (show (1:ℝ) < 2 by norm_num)
  apply ((P.disks ((n:ℤ)+1)).finite.smul x).of_isClosed_subset
    Metric.isClosed_closedBall
  intro y hy
  have e : P.d x y < (2:ℝ)^(n:ℤ) := by
    rw [zpow_natCast,P.dc]
    exact (Metric.mem_closedBall.mp hy).trans_lt h
  exact ⟨x⁻¹*y,P.near e,mul_inv_cancel_left x y⟩

end Basis
end Struble
end Homogeneous
