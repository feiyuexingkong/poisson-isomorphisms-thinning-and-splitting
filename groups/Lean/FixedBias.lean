module

public import ImageSample

@[expose] public section

/-!
# Symmetries preserve the perturbed distributions

We compare each test with its pullback on the stratum of the selected
size. The same trick works for a measure-preserving map defined by an
arbitrary Borel extension from a conull set.
-/

open MeasureTheory Set Function Filter TopologicalSpace IIDCloud EquivariantThinning.Cube
open FinitePoissonSplitting
noncomputable section
namespace PoissonGroups
namespace Signal

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} {G : Set (S ≃ᵐ S)}
    {a b : ℝ} {m i : ℕ} {R : Signal a b m} {W : History ν G} {T : S → S}
    {F : Cloud S → Cloud S}

def back (T : S → S) (i : ℕ) (U : Set (Cloud S)) :=
  {c | c.card = i} ∩ pushed T ⁻¹' U

omit [MeasurableSpace S] in
lemma hit_back {U : Set (Cloud S)} (hu : ∀ c ∈ U, c.card = i)
    {c : Cloud S} (he : (pushed T c).card = c.card) :
    hit (back T i U) c = hit U (pushed T c) := by
  by_cases h : pushed T c ∈ U
  · have mem : c ∈ back T i U := ⟨he.symm.trans (hu _ h),h⟩
    rw [hit,hit,indicator_of_mem mem,indicator_of_mem h]
  have mem : c ∉ back T i U := fun p => h p.2
  rw [hit,hit,indicator_of_notMem mem,indicator_of_notMem h]

variable [TopologicalSpace S] [SecondCountableTopology S] [T1Space S]
  [BorelSpace S] [StandardBorelSpace S]

lemma back_meas (mt : Measurable T) (i : ℕ) {U : Set (Cloud S)} (hu : MeasurableSet U) :
    MeasurableSet (back T i U) :=
  (measurableSet_eq_fun measurable_card measurable_const).inter ((measurable_pushed mt) hu)

variable [IsProbabilityMeasure ν] [NullSingletonClass ν]

omit [TopologicalSpace S] [SecondCountableTopology S] [T1Space S] [BorelSpace S] in
lemma score_back (mp : MeasurePreserving T ν ν) {U : Set (Cloud S)}
    (card : ∀ c ∈ U, c.card = i) :
    ∀ᵐ x ∂iid ν i, score (back T i U) x = score U (T ∘ x) := by
  filter_upwards [ae_injective ν i,(tuple_mp mp i).quasiMeasurePreserving.ae (ae_injective ν i)]
    with x hx ht
  rw [score,score,hit_back card (pushed_card hx ht (Finset.Subset.refl _)),pushed_sample hx ht]

omit [TopologicalSpace S] [SecondCountableTopology S] [T1Space S] [BorelSpace S] in
lemma base_back (mp : MeasurePreserving T ν ν) {U : Set (Cloud S)}
    (hu : MeasurableSet U) (card : ∀ c ∈ U, c.card = i) :
    base ν (back T i U) i = base ν U i :=
  (integral_congr_ae (score_back mp card)).trans
    (integral_preserved (tuple_mp mp i) (score_meas hu))

theorem Identified.fixed_bias (h : R.Identified W F)
    (hf : Thinning G F) (mp : MeasurePreserving T ν ν)
    (sym : ∀ᵐ c ∂process ν (a+b), F (pushed T c) = pushed T (F c))
    (hi : a < i) {U : Set (Cloud S)} (hu : MeasurableSet U) (card : ∀ c ∈ U, c.card = i) :
    bias (W i) (back T i U) = bias (W i) U := by
  let n := i+R.J
  have eq : ∫ x, hit (back T i U) (F (sample x)) ∂iid ν n =
      ∫ x, hit U (F (sample x)) ∂iid ν n := by
    have hm : Measurable (fun x : Tuple S n => hit U (F (sample x))) :=
      (hit_meas hu).comp (hf.meas.comp measurable_sample)
    refine (integral_congr_ae ?_).trans (integral_preserved (tuple_mp mp n) hm)
    filter_upwards [ae_injective ν n,(tuple_mp mp n).quasiMeasurePreserving.ae (ae_injective ν n),
      process_to_iid (add_pos R.h.cpos R.h.dpos) sym n] with x hx ht he
    rw [hit_back card (pushed_card hx ht (hf.sub _)),← he,pushed_sample hx ht]
  have e := h i hi _ (back_meas mp.measurable i hu) (fun _ hc => hc.1)
  rw [eq,h i hi U hu card,base_back mp hu card] at e
  have p := mul_left_cancel₀ (R.pos i hi _ (le_refl _)).ne' e
  exact mul_left_cancel₀ (R.start i hi).ne' (sub_right_inj.mp p).symm

end Signal
end PoissonGroups
