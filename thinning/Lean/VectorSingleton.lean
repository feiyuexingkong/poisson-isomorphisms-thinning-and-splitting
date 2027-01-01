module

public import MarkedMix
public import ComponentLaw
public import FullCharges

@[expose] public section

/-!
# Uniform singleton selection from every occupied coordinate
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

open Rounding CircleRows Pair

def LocalOrders : Prop :=
  ∀ i n, 2 ≤ n → Nonempty (Ordered (F.comp i) F.G n)

variable [StandardBorelSpace S]

lemma local_orders (d : ∀ i, PairStatistic (F.comp i) F.G) : F.LocalOrders :=
  fun i _ h => order_if_unblocked (fun g hg => F.preserves g hg i) (d i) (F.component_tau i) h

lemma positions_one (i : I) {B : Set (Cloud S)} (b : MeasurableSet B) :
    (F.positions i 1).real B = (F.comp i).real (single ⁻¹' B) := by
  rw [positions,measureReal_def,Measure.map_apply measurable_sample b]
  exact pointProb_one _ b

lemma select_one (o : F.LocalOrders) (i : I) {n : ℕ} (hn : 0 < n) :
    ∃ T, Thinning F.G T ∧ (F.positions i n).map T = F.positions i 1 := by
  rcases (Nat.succ_le_of_lt hn).eq_or_lt with h|h
  · subst n
    exact ⟨id,Thinning.identity,Measure.map_id⟩
  obtain ⟨u⟩ := o i n h
  exact ⟨_,u.valid h,u.keep_law h⟩

lemma vector_one (o : F.LocalOrders) (y : I → ℕ) (i : I) (h : 0 < y i) :
    ∃ K, F.VectorRule K ∧ ∀ B, MeasurableSet B →
      (F.conditional y).real (K ⁻¹' B) = (F.comp i).real (single ⁻¹' B) := by
  obtain ⟨T,u,t⟩ := F.select_one o i h
  refine ⟨_,F.eval_rule u i,fun B b => ?_⟩
  have p : MeasurePreserving (Function.eval i) (F.conditional y) (F.positions i (y i)) :=
    measurePreserving_eval (fun j => F.positions j (y j)) i
  rw [preimage_comp,p.measureReal_preimage (b.preimage u.meas).nullMeasurableSet,
    ← F.positions_one i b,← t,measureReal_def,measureReal_def,Measure.map_apply u.meas b]

lemma vector_weighted (o : F.LocalOrders) (y : I → ℕ) (i : I) (v : ℝ)
    (u : y i = 0 → v = 0) :
    ∃ K, F.VectorRule K ∧ ∀ B, MeasurableSet B →
      v * (F.conditional y).real (K ⁻¹' B) = v * (F.comp i).real (single ⁻¹' B) := by
  by_cases h : y i = 0
  · exact ⟨_,F.empty_rule,fun _ _ => by rw [u h,zero_mul,zero_mul]⟩
  obtain ⟨K,t,e⟩ := F.vector_one o y i (Nat.pos_of_ne_zero h)
  exact ⟨K,t,fun _ b => congrArg (v * ·) (e _ b)⟩

theorem LocalOrders.drop {F : Family I S} (o : F.LocalOrders)
    (y : I → ℕ) (i : I) (h : 0 < y i) : Nonempty (F.MarkedDrop (duplicate y i) y) := by
  obtain ⟨u⟩ := o i (y i+1) (Nat.succ_le_succ h)
  exact F.marked_drop u

end Family
end Tori
end EquivariantThinning
