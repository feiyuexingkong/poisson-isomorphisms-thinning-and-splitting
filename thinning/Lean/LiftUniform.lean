module

public import SubsetProduct

@[expose] public section

/-!
# Lifting the relative uniform variable when some positions are isolated
-/
open MeasureTheory Set Filter
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Cube

lemma prod_real_symm {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    {μ : Measure S} {ν : Measure T} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {A : Set (S × T)} (m : MeasurableSet A) :
    (μ.prod ν).real A = ∫ y, μ.real ((fun x => (x,y)) ⁻¹' A) ∂ν := by
  rw [← integral_indicator_one m]
  rw [integral_prod_symm (A.indicator (1 : S × T → ℝ)) (integrable_const (1:ℝ) |>.indicator m)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  exact integral_indicator_one (m.preimage (measurable_prodMk_right (y := y)))

variable {I S : Type*} [Fintype I] [MeasurableSpace S] {G : Set (S ≃ᵐ S)}
variable (P : I → Prop) (μ : I → Measure S) [∀ i, IsProbabilityMeasure (μ i)]

lemma restrict_integral {D : Set (Subtype P → S)} (d : MeasurableSet D)
    {H : Set (I → S)} (m : MeasurableSet H) :
    (Measure.pi μ).real (part P ⁻¹' D ∩ H) =
      ∫ y, (Measure.pi (fun i : Subtype P => μ i.val)).real
        (D ∩ (fun x => combine P x y) ⁻¹' H) ∂Measure.pi μ := by
  have l := (d.preimage (part_meas P)).inter m
  have b := mp_combine P μ
  rw [← b.measureReal_preimage l.nullMeasurableSet,prod_real_symm (l.preimage b.measurable)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  apply congrArg
  ext x
  simp [part_combine]

omit [Fintype I] [MeasurableSpace S] in
lemma blind_combine {H : Set (I → S)} {i : I} (a : P i) (d : Blind i H) (y : I → S) :
    Blind (⟨i,a⟩ : Subtype P) ((fun x => combine P x y) ⁻¹' H) := by
  intro x z k
  refine d _ _ (fun j h => ?_)
  by_cases b : P j
  · simp only [combine,dite_eq_left b]
    exact k _ (fun e => h (congrArg Subtype.val e))
  · simp [combine,b]

theorem lift_fraction {B : Set (Subtype P → S)} {u : (Subtype P → S) → ℝ}
    (m : MeasurableSet B) (r : RelativeUniform (fun i : Subtype P => μ i.val) G B u)
    {t : ℝ} (lo : 0 ≤ t) (hi : t ≤ 1) {H : Set (I → S)}
    (mh : MeasurableSet H) {i : I} (a : P i) (d : Blind i H) :
    (Measure.pi μ).real (part P ⁻¹' ({x | u x ≤ t} ∩ B) ∩ H) =
      t * (Measure.pi μ).real (part P ⁻¹' B ∩ H) := by
  rw [restrict_integral P μ ((measurableSet_le r.meas measurable_const).inter m) mh,
    restrict_integral P μ m mh,← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  exact r.law t lo hi _ (mh.preimage ((combine_meas P).comp measurable_prodMk_right))
    ⟨_,blind_combine P a d y⟩

end Cube
end EquivariantThinning
