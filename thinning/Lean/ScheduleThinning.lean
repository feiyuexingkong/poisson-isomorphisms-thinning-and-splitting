module

public import RowDispatch

@[expose] public section

/-!
# The global point-process law, including the mass of the empty configuration
-/
open MeasureTheory Set Filter
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Tori
namespace Family
open Cube EquivariantThinning.Ordering IIDCloud

variable {I S : Type*} [Fintype I] [MeasurableSpace S]
variable (F : Family I S)

open TV Counts CircleRows Bands
variable [StandardBorelSpace S] {a b : ℝ}

lemma law_from_nonempty {T : Cloud S → Cloud S} (ha : 0 ≤ a) (hb : 0 ≤ b) (m : Measurable T)
    (e : ∀ B : Set (Cloud S), MeasurableSet B → ∅ ∉ B →
      (process F.law (pois a)).real (T ⁻¹' B) = (process F.law (pois b)).real B) :
    (process F.law (pois a)).map T = process F.law (pois b) := by
  have p := process_probability F.law (pois_law ha)
  have q := process_probability F.law (pois_law hb)
  ext B mB
  rw [Measure.map_apply m mB,← measureReal_eq_measureReal_iff]
  by_cases h : (∅ : Cloud S) ∈ B
  · have t := e Bᶜ mB.compl (not_not.mpr h)
    rw [preimage_compl,measureReal_compl (mB.preimage m),measureReal_compl mB,
      probReal_univ,probReal_univ] at t
    exact sub_right_inj.mp t
  exact e B mB h

theorem realize_schedule (o : F.LocalOrders) (w : F.EqualWeights)
    (l : Low (Fintype.card I) a b) {s : (I → ℕ) → I → ℝ} (r : CircleRows.Schedule a b s) :
    Feasible F.law F.G (pois a) (pois b) := by
  choose K h using fun z => F.row_rule o l (r.allowed z)
  have t := F.vector_thinning (F.dispatch_rule (fun z => (h z).1))
  exact ⟨_,t,F.law_from_nonempty l.pos.le l.nonneg t.meas
    (fun _ m e => F.output_nonempty w l.pos.le l.nonneg r.total h m e)⟩

theorem sufficient (o : F.LocalOrders) (w : F.EqualWeights)
    (hm : 2 ≤ Fintype.card I) (ha : 0 < a) (l : a ≤ 1 / Fintype.card I)
    (hb : 0 ≤ b) (t : test (Fintype.card I) a b) :
    Feasible F.law F.G (pois a) (pois b) := by
  obtain ⟨_,r⟩ := CircleRows.schedule hm ha l hb t
    (F.counts_tail w ha.le 3) (F.counts_tail w hb 2)
  obtain ⟨_,hk,v⟩ := t
  exact F.realize_schedule o w ⟨hm,ha,l,hb,criterion_U hm ha hk v⟩ r

end Family
end Tori
end EquivariantThinning
