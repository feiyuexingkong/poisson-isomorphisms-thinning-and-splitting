module

public import SegmentInverse
public import CodeUniformReal

@[expose] public section

/-! # The actual disjoint union of finite segment records is standard Borel -/
open MeasureTheory Set Filter Function
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry.Segment

variable {E : Type*} [MeasurableSpace E]


-- Adapted from 同一映射的泊松同构/Lean/CloudStandard.lean, IIDCloud.standardBorel_retract.
lemma retract_standard {A B : Type*} [MeasurableSpace A]
    [MeasurableSpace B] [StandardBorelSpace B] {f : A → B} {g : B → A}
    (hf : Measurable f) (hg : Measurable g) (h : LeftInverse g f) :
    StandardBorelSpace A := by
  have hr : MeasurableSet (range f) := by
    have eq : range f = {y | f (g y) = y} :=
      Set.ext fun y => ⟨by rintro ⟨x,rfl⟩; rw [mem_ofPred_eq,h x], fun hy => ⟨g y,hy⟩⟩
    rw [eq]
    exact measurableSet_eq_fun (hf.comp hg) measurable_id
  let e := (MeasurableEmbedding.of_measurable_inverse hf hr hg h).equivRange
  let := hr.standardBorel
  let := upgradeStandardBorel (range f)
  let t := TopologicalSpace.induced e inferInstance
  refine ⟨⟨t, ⟨?_⟩, e.toEquiv.polishSpace_induced⟩⟩
  rw [borel_comap, ← eq_borel_upgradeStandardBorel (range f)]
  exact e.measurableEmbedding.comap_eq.symm

instance piece_standard [StandardBorelSpace E] : StandardBorelSpace (Piece E) := by
  let f : Piece E → ℕ × (ℕ → E) := fun p => (p.1,fun i => get i p)
  let g : ℕ × (ℕ → E) → Piece E := fun z => ⟨z.1,fun j => z.2 j.val⟩
  have mf : Measurable f := size_meas.prodMk (measurable_pi_iff.mpr fun i => get_meas i)
  have mg : Measurable g := by
    apply measurable_from_prod_countable_right
    intro n
    exact (mk_meas n).comp (measurable_pi_iff.mpr fun i : Fin (n+2) => measurable_pi_apply i.val)
  apply retract_standard mf mg
  intro p
  change (⟨p.1,fun i => get i.val p⟩ : Piece E) = p
  rw [show (fun i : Fin (p.1+2) => get i.val p) = p.2 from funext (get_val p)]

end RenewalSymmetry.Segment
