module

public import SegmentPalm
public import PalmParsing

@[expose] public section

/-! # The inward-arrow boundary is a stationary parsing with radius one -/
open MeasureTheory Set Filter Function
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry.Segment

variable {E : Type*} [MeasurableSpace E]


open RenewalSymmetry.Palm.Line
variable {L R : Set E} {φ : E → E}

omit [MeasurableSpace E] in
lemma exact_stitch {y : Series (Piece E)} (d : Disjoint L R)
    (g : ∀ i, y i ∈ admissible L R) : ExactCuts (boundary L R) y := by
  have e := records_stitch_of_good y g d
  have v : ∀ i, records L R (stitch y) i ∈ admissible L R := by rwa [e]
  intro z
  rw [← edge_iff]
  constructor
  · intro hz
    obtain ⟨i,l,u⟩ := cover y z
    rcases l.eq_or_lt with h | h
    · exact ⟨i,h⟩
    exact False.elim (no_internal v i z (by rwa [e]) (by rwa [e]) hz)
  rintro ⟨i,rfl⟩
  simpa only [e] using start_edge v i

theorem parsing {μ : Measure E} [IsProbabilityMeasure μ] (c : Colors μ L R)
    (a : φ ⁻¹' L = R) (b : φ ⁻¹' R = L) :
    Parsing μ (law μ L R) (boundary L R) φ := by
  let := law_prob c
  refine ⟨boundary_meas c.left c.right,?_,⟨1,?_⟩,?_,?_,?_⟩
  · exact (boundary_mass c).trans_ne (mul_ne_zero c.pr c.pl)
  · intro x y e
    simp only [boundary,mem_ofPred_eq,e (-1) (by decide),e 0 (by decide)]
  · intro x
    simp only [rev,boundary,mem_ofPred_eq,neg_neg,sub_self,neg_zero,zero_sub]
    change (x 0 ∈ φ ⁻¹' R ∧ x (-1) ∈ φ ⁻¹' L) ↔ _
    rw [a,b,and_comm]
  · rw [← palm_pointed]
    exact stitch_preserves c
  have ev : ∀ᵐ y ∂Palm.Line.iid (law μ L R), ∀ i, y i ∈ admissible L R := by
    rw [ae_all_iff]
    intro i
    exact (iid_eval (law μ L R) i).quasiMeasurePreserving.ae (admissible_ae c)
  exact ev.mono fun _ h => exact_stitch c.disjoint h

end RenewalSymmetry.Segment
