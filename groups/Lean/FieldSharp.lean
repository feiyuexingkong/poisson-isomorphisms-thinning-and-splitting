module

public import FieldOptimal

@[expose] public section

/-!
# All three errors at every level

Rates a and b in this theorem are base-block means. The window means
are obtained by multiplication by the number of base blocks. The same
pair of algorithms gives the errors on every finite parent cell.
-/

open MeasureTheory Set Filter Function IIDCloud EquivariantThinning.Cube
open UniversalPoisson.Codes FinitePoissonSplitting
open scoped ENNReal

noncomputable section
namespace PoissonGroups
namespace Binary

variable {I S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
  {ν : Measure S} [IsProbabilityMeasure ν] [NullSingletonClass ν] {a b : ℝ}
  {A B : Coloring I S} {ha : 0 < a} {hb : 0 < b}
  {N : Nest I} {F H : Cloud S → Cloud S}

lemma forced_prob (C : Finset I)
    (p : ∀ X i, Allocated (X i) (Marked.erase (A X i)) (Marked.erase (B X i)))
    {c : ℝ} {hc : 0 < c}
    (b0 : MeasurePreserving B (clouds I ν hc) (clouds I (ν.prod unitLaw) hb)) :
    (clouds I ν hc).real (forced C B) =
      Real.exp (-b * C.card) - Real.exp (-c * C.card) := by
  have := prob_clouds (I := I) ν hc
  have sub := silent_sub p C
  have e : forced C B ∪ silent C = B ⁻¹' silent C := sdiff_union_of_subset sub
  have d : forced C B ∩ silent C = ∅ := by
    ext X
    simp [forced]
  have z := measureReal_union_add_inter (μ := clouds I ν hc)
    (s := forced C B) (t := silent C) (silent_meas C)
  rw [e,d,measureReal_empty,add_zero,silent_prob,
    b0.measureReal_preimage (silent_meas C).nullMeasurableSet,silent_prob] at z
  exact eq_sub_of_add_eq z.symm

def ExactCell (C : Finset I) (μ : Measure (I → Cloud S)) (a b : ℝ)
    (A B : Coloring I S) : Prop :=
  risk μ (trim C) (trim C ∘ A) =
      Real.exp (-b * C.card) - Real.exp (-(a+b) * C.card) ∧
  risk μ (trim C) (trim C ∘ B) =
      Real.exp (-a * C.card) - Real.exp (-(a+b) * C.card) ∧
  risk μ (trim C) (fun X => (trim C (A X),trim C (B X))) =
      Real.exp (-b * C.card) + Real.exp (-a * C.card) -
        2 * Real.exp (-(a+b) * C.card)

theorem MarkedHierarchy.exact [Countable I]
    (h : MarkedHierarchy N ν ha hb F H A B) (i : I) (k : ℕ) :
    ExactCell (N.cell i k) (clouds I ν (add_pos ha hb)) a b A B := by
  have := prob_clouds (I := I) ν (add_pos ha hb)
  let C := N.cell i k
  have p := h.part
  have q := fun X j => Marked.swap_part (p X j)
  have l := optimal ha p h.left h.hereA i k
  have r := optimal hb q h.right h.hereB i k
  have a1 := forced_prob C p h.right
  have a2 := forced_prob C q h.left
  refine ⟨l.exact_risk.trans a1,r.exact_risk.trans a2,(l.both r).exact_risk.trans ?_⟩
  have d : forced C B ∩ forced C A = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro X ⟨⟨b0,e⟩,a0,_⟩
    apply e
    intro j hj
    exact (Marked.alone (h.part X j) (b0 _ hj)).trans (Marked.erase_eq_empty.mpr (a0 _ hj))
  have z := measureReal_union_add_inter (μ := clouds I ν (add_pos ha hb))
    (s := forced C B) (t := forced C A)
    ((h.left.measurable (silent_meas C)).diff (silent_meas C))
  rw [d,measureReal_empty,add_zero,a1,a2] at z
  change _ = Real.exp (-b * C.card) + Real.exp (-a * C.card) - 2 * Real.exp (-(a+b) * C.card)
  exact z.trans (by ring)

theorem sharp_hierarchy [Countable I] [Infinite I] [MeasurableSpace I]
    [MeasurableSingletonClass I] (N : Nest I) {m : ℕ} (K : Frames I S m)
    (q : AdequateFrames ν K) {G : Set (S ≃ᵐ S)}
    (hG : ∀ g ∈ G, MeasurePreserving g ν ν) (codes : ∀ n, m < n → Nonempty (OrderCode ν G n))
    (hm : 2 ≤ m) (ha : 0 < a) (hb : 0 < b) (T : CountPlan a b m) :
    ∃ F H A B, BlockSplit ν G a b m F H ∧ MarkedHierarchy N ν ha hb F H A B ∧
      ∀ i k, ExactCell (N.cell i k) (clouds I ν (add_pos ha hb)) a b A B := by
  obtain ⟨F,H,A,B,s,h⟩ := hierarchy N K q hG codes hm ha hb T
  exact ⟨F,H,A,B,s,h,h.exact⟩

end Binary
end PoissonGroups
