module

public import Conditional
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

/-! # The obstruction on Euclidean space with Lebesgue measure -/
open Set Metric Bornology Filter Function MeasureTheory
open scoped NNReal ENNReal
noncomputable section
namespace UniversalPoisson
open Config

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Process (d : ℕ) := Config (Space d)

/-- A family of homogeneous Poisson laws on Euclidean configurations. -/
def Laws {d : ℕ} (P : ℝ≥0 → Measure (Process d)) : Prop :=
  ∀ r, 0 < r → Poisson volume r (P r)

variable {d : ℕ} {P : ℝ≥0 → Measure (Process d)} {F : Process d → Process d}

/-- Theorem 1.2, first assertion. Even a decoder for the open unit ball
with a finite window at just one source is impossible. -/
theorem no_finitary_inverse (h : Laws P)
    {r s : ℝ≥0} (hr : 0 < r) (hs : 0 < s) (hrs : r ≠ s)
    (mf : Measurable F) (fr : Centered (P r) F)
    (er : Commuting (P r) F) (es : Commuting (P s) F)
    (same : (P r).map F = (P s).map F) :
    ¬ ∃ G : Process d → Process d, Measurable G ∧ Centered ((P s).map F) G ∧
        ∀ᵐ x ∂P s, cut (ball 0 1) (G (F x)) = cut (ball 0 1) x := by
  rintro ⟨G,mg,hg,inv⟩
  exact (h r hr).no_inverse (h s hs) hs hrs (measure_ball_pos volume _ zero_lt_one)
    mf fr er es same mg hg inv

/-- Theorem 1.2, second assertion. No regular conditional law is assumed.
The conditioning is the sigma algebra of the output in C. -/
theorem bounded_observation (h : Laws P)
    (mf : Measurable F) (hf : ∀ r, 0 < r → Centered (P r) F)
    (he : ∀ r, 0 < r → Commuting (P r) F)
    (same : ∀ r s, 0 < r → 0 < s → (P r).map F = (P s).map F)
    {B C : Set (Space d)} (hb : MeasurableSet B) (bb : IsBounded B) (pb : 0 < volume B)
    (hc : MeasurableSet C) (bc : IsBounded C) {r : ℝ≥0} (hr : 0 < r) :
    let obs := MeasurableSpace.comap (cut C ∘ F) inferInstance
    ∀ᵐ x ∂P r, 0 < (P r)[{z | count B z = 0}.indicator (fun _ => (1:ℝ)) | obs] x ∧
      ∀ m : ℕ, 0 < (P r)[{z | m < count B z}.indicator (fun _ => (1:ℝ)) | obs] x := by
  have hu : Common volume F ((P r).map F) := fun s hs =>
    ⟨P s,h s hs,hf s hs,he s hs,same s r hs hr⟩
  exact (h r hr).conditional_positive hr mf (he r hr) hu hb bb pb hc bc

end UniversalPoisson
