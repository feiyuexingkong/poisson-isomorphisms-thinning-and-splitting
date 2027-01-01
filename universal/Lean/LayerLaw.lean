module

public import PoissonWindows
public import NoInverse

@[expose] public section

/-!
# Local equivalence of any two positive intensities

On fixing the count k in the observing region, changing intensity
multiplies every avoidance probability by the same positive factor.
A generating class then suffices. No regular conditional distribution
of point locations is used.
-/

open MeasureTheory Set Metric Bornology Function MeasurableSpace
open scoped NNReal ENNReal

noncomputable section
namespace UniversalPoisson
open Config

variable {E : Type*} [MetricSpace E] [MeasurableSpace E]
  {η : Measure E} {r s : ℝ≥0} {μ ν : Measure (Config E)} {A B : Set E}

namespace Config

def layer (μ : Measure (Config E)) (A : Set E) (n : ℕ) : Measure (Config E) :=
  (μ.restrict (count A ⁻¹' {n})).map (cut A)

theorem layer_apply (ha : MeasurableSet A) (n : ℕ)
    {U : Set (Config E)} (hu : MeasurableSet U) :
    layer μ A n U = μ (cut A ⁻¹' U ∩ count A ⁻¹' {n}) := by
  rw [layer, Measure.map_apply (measurable_cut ha) hu,
    Measure.restrict_apply ((measurable_cut ha) hu)]

omit [MeasurableSpace E] in
theorem count_avoid (A B : Set E) (n : ℕ) :
    miss (A ∩ B) ∩ count A ⁻¹' {n} =
      miss (A ∩ B) ∩ count (A \ B) ⁻¹' {n} := by
  ext x
  refine and_congr_right fun h => ?_
  have hh : x.pts ∩ A = x.pts ∩ (A \ B) := by
    have he := (in_miss x).mp h
    ext z
    simp only [mem_inter_iff,mem_sdiff]
    constructor
    · rintro ⟨hz,ha⟩
      refine ⟨hz,ha, fun hb => ?_⟩
      have hx : z ∈ x.pts ∩ (A ∩ B) := ⟨hz,ha,hb⟩
      rw [he] at hx
      exact hx
    · exact fun hz => ⟨hz.1,hz.2.1⟩
  simp only [mem_preimage, mem_singleton_iff, count, hh]

end Config

namespace Poisson

def density (r : ℝ≥0) (v : ℝ) (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(r:ℝ)*v) * (r:ℝ)^n)

theorem density_pos (hr : 0 < r) (v : ℝ) (n : ℕ) : 0 < density r v n := by
  unfold density
  have hr' : 0 < (r:ℝ) := hr
  exact ENNReal.ofReal_pos.mpr (mul_pos (Real.exp_pos _) (pow_pos hr' _))

variable (P : Poisson η r μ)
include P

theorem layer_miss (ha : MeasurableSet A) (ba : IsBounded A)
    (hb : MeasurableSet B) (bb : IsBounded B) (n : ℕ) :
    layer μ A n (miss B) = density r (η.real A) n *
      ENNReal.ofReal (η.real (A \ B) ^ n / n.factorial) := by
  have hc := ha.inter hb
  have bc := ba.subset (inter_subset_left (t := B))
  have hd := ha.diff hb
  have bd : IsBounded (A \ B) := ba.subset sdiff_subset
  have dis : Disjoint (A ∩ B) (A \ B) :=
    disjoint_left.mpr fun _ hz hw => hw.2 hz.2
  have add : η.real A = η.real (A ∩ B) + η.real (A \ B) := by
    rw [← measureReal_union dis hd (P.finite _ bc) (P.finite _ bd),inter_union_sdiff]
  have hi := (P.indep hc hd dis).measure_inter_preimage_eq_mul
    (miss (A ∩ B)) (count (A \ B) ⁻¹' {n}) (measurable_miss hc bc)
    ((P.mcount _ hd bd) (measurableSet_singleton n))
  have eq : cut (A \ B) ⁻¹' (count (A \ B) ⁻¹' {n}) = count (A \ B) ⁻¹' {n} := by
    ext x
    simp only [mem_preimage,cut_count (Subset.rfl (s := A \ B))]
  rw [cut_miss, inter_self, eq] at hi
  rw [layer_apply ha n (measurable_miss hb bb),cut_miss,count_avoid,
    hi,P.avoid hc bc,P.mass hd bd,density,add,mul_add,Real.exp_add,mul_pow,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

theorem layer_ratio (Q : Poisson η s ν)
    (ha : MeasurableSet A) (ba : IsBounded A) (n : ℕ) :
    density s (η.real A) n • layer μ A n = density r (η.real A) n • layer ν A n := by
  have := P.prob
  have : IsFiniteMeasure (layer μ A n) := by unfold layer; infer_instance
  have : IsFiniteMeasure (density s (η.real A) n • layer μ A n) := by
    constructor
    rw [smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  apply Config.law_ext
  intro B hb bb
  rw [smul_apply,smul_apply,P.layer_miss ha ba hb bb n,
    Q.layer_miss ha ba hb bb n,smul_eq_mul,smul_eq_mul,mul_left_comm]

theorem cut_ac (Q : Poisson η s ν) (hs : 0 < s)
    (ha : MeasurableSet A) (ba : IsBounded A) :
    μ.map (cut A) ≪ ν.map (cut A) := by
  apply Measure.AbsolutelyContinuous.mk
  intro U hu hn
  rw [Measure.map_apply (measurable_cut ha) hu] at hn ⊢
  have hz : ∀ n : ℕ, μ (cut A ⁻¹' U ∩ count A ⁻¹' {n}) = 0 := by
    intro n
    have ht := congrArg (fun m : Measure (Config E) => m U) (P.layer_ratio Q ha ba n)
    rw [smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,
      layer_apply ha n hu,layer_apply ha n hu, measure_mono_null inter_subset_left hn,
      mul_zero] at ht
    exact (mul_eq_zero.mp ht).resolve_left (density_pos hs _ n).ne'
  apply measure_mono_null _ (measure_iUnion_null hz)
  intro x hx
  exact mem_iUnion.mpr ⟨count A x,hx,rfl⟩

theorem local_ac [OpensMeasurableSpace E] (Q : Poisson η s ν)
    (hs : 0 < s) (o : E) : LocalAC (window o) μ ν :=
  fun _ => P.cut_ac Q hs measurableSet_closedBall isBounded_closedBall

end Poisson
end UniversalPoisson
