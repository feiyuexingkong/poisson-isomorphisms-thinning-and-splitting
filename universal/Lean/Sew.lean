module

public import AppendStream

@[expose] public section

/-! # One seed for the concatenated stream -/
open MeasureTheory Function Set Filter ProbabilityTheory Bornology
open scoped Classical NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Tree
open Codes Config Forest

def woven (n : ℕ) (z : ℝ × ℝ) : Stream × ℝ :=
  (append n (word z.1,word z.2),(splitCode.sample () z.2).2)

theorem woven_mp (n : ℕ) :
    MeasurePreserving (woven n) (unitLaw.prod unitLaw) (streamLaw.prod unitLaw) := by
  have h : MeasurePreserving word unitLaw streamLaw := ⟨word_meas,word_law⟩
  have k : MeasurePreserving (splitCode.sample ()) unitLaw (streamLaw.prod unitLaw) :=
    ⟨splitCode.sample_meas _,splitCode.law _⟩
  exact ((append_mp n).prod (MeasurePreserving.id unitLaw)).comp
    ((IsoAt.unassoc _ _ _).mp.comp (h.prod k))

def sew (n : ℕ) : ℝ × ℝ → ℝ := splitCode.encode () ∘ woven n

theorem sew_mp (n : ℕ) : MeasurePreserving (sew n) (unitLaw.prod unitLaw) unitLaw :=
  (show MeasurePreserving (splitCode.encode ()) (streamLaw.prod unitLaw) unitLaw from
    ⟨splitCode.encode_meas _,splitCode.uniform _⟩).comp (woven_mp n)

theorem sew_meas : Measurable (uncurry sew) :=
  measurable_from_prod_countable_right fun n => (sew_mp n).measurable

theorem sew_word (n : ℕ) : ∀ᵐ z ∂unitLaw.prod unitLaw,
    word (sew n z) = append n (word z.1,word z.2) :=
  ((woven_mp n).quasiMeasurePreserving.ae (splitCode.value ())).mono fun _ h => congrArg Prod.fst h

end UniversalPoisson.Tree
