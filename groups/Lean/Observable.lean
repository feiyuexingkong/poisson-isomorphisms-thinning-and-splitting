module

public import ImageSample
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

@[expose] public section

/-!
# A centered injective Borel observable with asymmetric range

A short interval encodes the point itself. Adding a bump on a small
positive-measure set ensures that the negative of the observable cannot
have its distribution. This removes the sign ambiguity in even moments.
-/

open MeasureTheory Set Function Filter TopologicalSpace IIDCloud EquivariantThinning.Cube
open scoped ENNReal
noncomputable section
namespace PoissonGroups

variable {S : Type*} [MeasurableSpace S] {ν : Measure S}

structure Observable (ν : Measure S) where
  g : S → ℝ
  meas : Measurable g
  inj : Injective g
  norm : ∀ x, ‖g x‖ ≤ 1
  center : ∫ x, g x ∂ν = 0
  lower : ∀ x, -(1/4) < g x
  upper : 0 < ν {x | 1/4 < g x}

namespace Observable

lemma small_set (ν : Measure S) [TopologicalSpace S] [CompactSpace S]
    [BorelSpace S] [IsProbabilityMeasure ν] [NullSingletonClass ν] [ν.OuterRegular] :
    ∃ U : Set S, MeasurableSet U ∧ 0 < ν U ∧ ν.real U < 1/4 := by
  have ha (x : S) : ν {x} < ENNReal.ofReal (1/4) := by
    rw [measure_singleton]
    exact ENNReal.ofReal_pos.mpr (by norm_num)
  choose U hU op sm using fun x => ({x} : Set S).exists_isOpen_lt_of_lt _ (ha x)
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover U op
    (fun x _ => mem_iUnion.mpr ⟨x,hU x rfl⟩)
  obtain ⟨x,hx⟩ : ∃ x, 0 < ν (U x) := by
    by_contra! hn
    have z : ν (⋃ i ∈ t, U i) = 0 := by
      have h' : ν (⋃ i : ↥t, U i.val) = 0 :=
        measure_iUnion_null (fun i => nonpos_iff_eq_zero.mp (hn i.val))
      rw [iUnion_subtype] at h'
      exact h'
    exact one_ne_zero (by rw [← measure_univ (μ := ν)]; exact measure_mono_null ht z)
  refine ⟨U x,(op x).measurableSet,hx,?_⟩
  have v := (ENNReal.toReal_lt_toReal (measure_ne_top ν _) ENNReal.ofReal_ne_top).mpr (sm x)
  rwa [ENNReal.toReal_ofReal (by norm_num)] at v

lemma exists_observable (ν : Measure S) [TopologicalSpace S] [CompactSpace S]
    [BorelSpace S] [StandardBorelSpace S] [IsProbabilityMeasure ν]
    [NullSingletonClass ν] [ν.OuterRegular] : Nonempty (Observable ν) := by
  classical
  obtain ⟨U,hu,pos,sm⟩ := small_set ν
  let u := hit U
  let e (x : S) := 1 / (1 + Real.exp (embeddingReal S x))
  have me : Measurable e := measurable_const.div
    (measurable_const.add (measurable_embeddingReal S).exp)
  have lo (x : S) : 0 < e x := one_div_pos.mpr (add_pos zero_lt_one (Real.exp_pos _))
  have hi (x : S) : e x < 1 := (div_lt_one (add_pos zero_lt_one (Real.exp_pos _))).mpr
    (lt_add_of_pos_right _ (Real.exp_pos _))
  have inj : Injective e := by
    intro x y he
    apply (measurableEmbedding_embeddingReal S).injective
    apply Real.exp_injective
    simp only [e,one_div,inv_inj,add_right_inj] at he
    exact he
  let f (x : S) := u x / 2 + e x / 16
  have mf : Measurable f := ((hit_meas hu).div_const _).add (me.div_const _)
  have bi (x) : 0 ≤ f x ∧ f x < 1 := by
    have h : 0 ≤ u x ∧ u x ≤ 1 := hit_bounds _ _
    unfold f
    constructor <;> linarith [hi x,lo x]
  have it : Integrable f ν := EquivariantThinning.Boxes.int_bdd mf
    (fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (bi x).1]; exact (bi x).2.le)
  let c := ∫ x, f x ∂ν
  have cl : 0 ≤ c := integral_nonneg (fun x => (bi x).1)
  have cu : c < 1/4 := by
    have iu : Integrable u ν := EquivariantThinning.Boxes.int_bdd (hit_meas hu) (hit_norm U)
    have ib : Integrable (fun x => u x / 2 + 1/16) ν :=
      (iu.div_const 2).add (integrable_const _)
    have le := integral_mono it ib (fun x => by unfold f; linarith [hi x])
    rw [integral_add (iu.div_const 2) (integrable_const _),integral_div,
      show ∫ x, u x ∂ν = ν.real U from integral_indicator_one hu] at le
    simp only [integral_const,probReal_univ,one_smul] at le
    unfold c
    linarith
  have one {x : S} (hx : x ∈ U) : u x = 1 := indicator_of_mem hx _
  have zero {x : S} (hx : x ∉ U) : u x = 0 := indicator_of_notMem hx _
  refine ⟨⟨fun x => f x - c,mf.sub_const _,?_,?_,?_,?_,?_⟩⟩
  · intro x y he
    apply inj
    change f x - c = f y - c at he
    unfold f at he
    by_cases hx : x ∈ U <;> by_cases hy : y ∈ U
    · rw [one hx,one hy] at he
      linarith
    · rw [one hx,zero hy] at he
      linarith [lo x,hi y]
    · rw [zero hx,one hy] at he
      linarith [hi x,lo y]
    · rw [zero hx,zero hy] at he
      linarith
  · intro x
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith [(bi x).1,(bi x).2]
  · rw [integral_sub it (integrable_const _)]
    simp [c]
  · intro x
    linarith [(bi x).1]
  · refine pos.trans_le (measure_mono ?_)
    intro x hx
    change 1/4 < f x - c
    unfold f
    rw [one hx]
    linarith [lo x]

end Observable
end PoissonGroups
