module

public import IIDCloud

@[expose] public section

/-!
# Standard Borel structure for finite simple configurations

The actual counting sigma-field is used. No ambient order needs to be
preserved by the symmetries of a subsequent construction.
-/
open MeasureTheory Set Function
noncomputable section
namespace IIDCloud

theorem standardBorel_retract {A B : Type*} [MeasurableSpace A]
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

variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]

omit [StandardBorelSpace S] in
theorem measurable_on_classes {Y : Type*} [MeasurableSpace Y] {f : Cloud S → Y}
    (h : ∀ n, Measurable (f ∘ (Subtype.val : Class S n → Cloud S))) :
    Measurable f := by
  intro A ha
  have e : f ⁻¹' A = ⋃ n, Subtype.val '' ((f ∘ (Subtype.val : Class S n → Cloud S)) ⁻¹' A) := by
    ext a
    rw [mem_iUnion]
    constructor
    · exact fun h => ⟨a.card,⟨a,rfl⟩,h,rfl⟩
    · rintro ⟨n,b,hb,rfl⟩
      exact hb
  rw [e]
  exact MeasurableSet.iUnion fun n =>
    (MeasurableEmbedding.subtypeVal (measurableSet_eq_fun measurable_card
      (measurable_const (a := n)))).measurableSet_image' (h n ha)

def finitePack (a : Cloud S) : ℕ × ℝ :=
  (a.card,embeddingReal (Fin a.card → S) (enum ⟨a,rfl⟩))

theorem finitePack_class (n : ℕ) (a : Class S n) :
    finitePack a.val = (n,embeddingReal (Fin n → S) (enum a)) := by
  obtain ⟨a,rfl⟩ := a
  rfl

theorem measurable_finitePack : Measurable (finitePack (S := S)) := by
  apply measurable_on_classes
  intro n
  simp only [comp_def,finitePack_class]
  exact measurable_const.prodMk ((measurable_embeddingReal _).comp measurable_enum)

open scoped Classical in
def finiteUnpack (p : ℕ × ℝ) : Cloud S :=
  if _h : Nonempty (Fin p.1 → S) then
    sample ((measurableEmbedding_embeddingReal (Fin p.1 → S)).invFun p.2)
  else ∅

theorem measurable_finiteUnpack : Measurable (finiteUnpack (S := S)) := by
  apply measurable_from_prod_countable_right
  intro n
  by_cases h : Nonempty (Fin n → S)
  · simp only [finiteUnpack,dite_eq_left h]
    exact measurable_sample.comp (measurableEmbedding_embeddingReal _).measurable_invFun
  · simp only [finiteUnpack,dite_eq_right h]
    exact measurable_const

theorem left_finitePack : LeftInverse (finiteUnpack (S := S)) finitePack := by
  intro a
  let b : Class S a.card := ⟨a,rfl⟩
  have h : Nonempty (Fin a.card → S) := ⟨enum b⟩
  unfold finitePack finiteUnpack
  rw [dite_eq_left h]
  exact (congrArg sample ((measurableEmbedding_embeddingReal (Fin a.card → S)).leftInverse_invFun
    (enum b))).trans (enum_sample b)

instance : StandardBorelSpace (Cloud S) :=
  standardBorel_retract measurable_finitePack measurable_finiteUnpack left_finitePack

end IIDCloud
