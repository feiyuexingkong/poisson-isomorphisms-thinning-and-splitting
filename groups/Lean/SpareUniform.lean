module

public import RelativeCuts
public import KernelCode
public import OrbitPurification

@[expose] public section

/-!
# A spare uniform coordinate on each assignment

A new bisection tree on the actual decision set preserves the decision.
The seed is uniform jointly with any measurable function of the sample
that omits one coordinate. The conclusion is an equality of finite
measures and includes cells of zero probability.
-/

open MeasureTheory Set Filter Function IIDCloud EquivariantThinning.Cube
open UniversalPoisson.Codes
open scoped ENNReal

noncomputable section
namespace PoissonGroups

variable {S : Type*} [MeasurableSpace S] {n : ℕ}
  {G : Set (S ≃ᵐ S)} {ν : Measure S} {B H : Set (Tuple S n)} {u : Tuple S n → ℝ}

abbrev Spare (ν : Measure S) (G : Set (S ≃ᵐ S)) (B : Set (Tuple S n))
    (u : Tuple S n → ℝ) := RelativeUniform (fun _ : Fin n => ν) G B u

variable [IsProbabilityMeasure ν]

lemma seed_law (h : Spare ν G B u)
    (mh : MeasurableSet H) (bh : ∃ i, Blind i H) :
    ((iid ν n).restrict (B ∩ H)).map u = iid ν n (B ∩ H) • unitLaw := by
  apply Measure.ext_of_Iic
  intro t
  rw [Measure.map_apply h.meas measurableSet_Iic,Measure.restrict_apply (h.meas measurableSet_Iic),
    smul_apply,smul_eq_mul]
  rcases le_total t 1 with hi|hi
  · rw [unit_cdf hi]
    rcases le_or_gt 0 t with lo|lo
    · have e := h.law t lo hi H mh bh
      rw [inter_assoc] at e
      change (iid ν n).real (u ⁻¹' Iic t ∩ (B ∩ H)) = t * (iid ν n).real (B ∩ H) at e
      rw [← ofReal_measureReal (measure_ne_top (iid ν n) _),e,
        ENNReal.ofReal_mul lo,ofReal_measureReal (measure_ne_top _ _),mul_comm]
    have empty : u ⁻¹' Iic t = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun x hx => lo.not_ge ((h.unit x).1.trans hx)
    rw [empty,empty_inter,measure_empty,ENNReal.ofReal_of_nonpos lo.le,mul_zero]
  have full : u ⁻¹' Iic t = univ := eq_univ_of_forall fun x => (h.unit x).2.trans hi
  have full' : unitLaw (Iic t) = 1 :=
    le_antisymm prob_le_one (by
      have p := measure_mono (μ := unitLaw) (Iic_subset_Iic.mpr hi)
      rwa [unit_cdf le_rfl,ENNReal.ofReal_one] at p)
  rw [full,univ_inter,full',mul_one]

theorem spare_joint {Y : Type*} [MeasurableSpace Y] (h : Spare ν G B u)
    {f : Tuple S n → Y} (mf : Measurable f)
    (omitOne : ∃ i, ∀ x y : Tuple S n, (∀ j, j ≠ i → x j = y j) → f x = f y) :
    ((iid ν n).restrict B).map (fun x => (f x,u x)) =
      (((iid ν n).restrict B).map f).prod unitLaw := by
  obtain ⟨i,hi⟩ := omitOne
  apply Measure.ext_prod
  intro A V ma mv
  have bl : Blind i (f ⁻¹' A) := by
    intro x y same
    simp only [mem_preimage,hi x y same]
  have law := congrArg (fun ρ : Measure ℝ => ρ V) (seed_law h (mf ma) ⟨i,bl⟩)
  simp only [Measure.map_apply h.meas mv,Measure.restrict_apply (h.meas mv),
    smul_apply,smul_eq_mul] at law
  rw [Measure.map_apply (mf.prodMk h.meas) (ma.prod mv),
    Measure.restrict_apply ((mf.prodMk h.meas) (ma.prod mv)),Measure.prod_prod,
    Measure.map_apply mf ma,Measure.restrict_apply (mf ma),inter_comm (f ⁻¹' A) B]
  rw [← law]
  congr 1
  ext x
  simp only [mem_preimage,mem_inter_iff,mem_prod]
  tauto

theorem Decision.spare {J : Type*} [NeZero n] (D : Decision ν G n J)
    (C : OrderCode ν G n) (hG : ∀ g ∈ G, MeasurePreserving g ν ν) :
    ∃ u : J → Tuple S n → ℝ, ∀ j, Spare ν G (D.D j 1) (u j) := by
  have cuts := cuts_of_code (fun g hg _ => hG g hg) C.meas C.diffuse C.stable
  choose u hu using fun j => relative_uniform cuts (D.meas j 1) (D.stable j 1)
  exact ⟨u,hu⟩

end PoissonGroups
