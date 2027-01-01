module

public import CenterOrientation
public import Unrestricted

@[expose] public section

/-!
# Converting between proper count distributions and count transport schedules
-/
open MeasureTheory Set Filter IIDCloud
open scoped Classical
noncomputable section
namespace EquivariantThinning.Tori.Late.Cycle
open Cube EquivariantThinning.Ordering Repair

variable {p n : ℕ} [Fact p.Prime] {S : Type*} [MeasurableSpace S]

open Counts

def extend (v : Fin n → ℝ) : Counts.Seq := fun k => if h : k < n then v ⟨k,h⟩ else 0

@[simp] lemma extend_eq (v : Fin n → ℝ) (i : Fin n) : extend v i = v i := dite_eq_left i.isLt

lemma extend_schedule {v : Fin n → ℝ} (hv : ∀ i, 0 ≤ v i) (tv : ∑ i, v i = 1) :
    Schedule n (extend v) 1 := by
  have s : ∀ k, n ≤ k → extend v k = 0 := fun _ h => dite_eq_right (not_lt.mpr h)
  refine ⟨zero_lt_one,fun k => ?_,?_,s⟩
  · by_cases h : k < n
    · rw [extend,dite_eq_left h]
      exact hv ⟨k,h⟩
    rw [s _ (le_of_not_gt h)]
  · have e : ∑ k ∈ Finset.range n, extend v k = 1 := by
      rw [Finset.sum_range]
      simpa only [extend_eq] using tv
    rw [← e]
    exact hasSum_sum_of_ne_finset_zero fun k h => s _ (le_of_not_gt (mt Finset.mem_range.mpr h))

lemma realizes_of_deliver {v : Fin n → ℝ} {ν : Measure S} {U : LabelRule S n}
    (s : Schedule n (extend v) 1) (h : Delivers ν 1 (extend v) U) : Realizes ν v U := by
  intro B m
  have e : HasSum (fun k => extend v k * pointProb ν k B)
      (∑ k ∈ Finset.range n, extend v k * pointProb ν k B) :=
    hasSum_sum_of_ne_finset_zero fun k h => by
      rw [s.supp k (le_of_not_gt (mt Finset.mem_range.mpr h)),zero_mul]
  have q := (h B m).unique e
  rw [one_mul,Finset.sum_range] at q
  simpa only [extend_eq] using q

lemma descend_row [StandardBorelSpace S] {G : Set (S ≃ᵐ S)} {f : LabelRule S n}
    (h : Row G f) : ∃ T, Thinning G T ∧ T ∘ sample = f := by
  let M (m : ℕ) : LabelRule S m := if e : m = n then e.symm ▸ f else fun _ => ∅
  have a : ∀ m, Row G (M m) := by
    intro m
    by_cases e : m = n
    · subst m
      simpa only [M,dite_eq_left rfl] using h
    rw [show M m = _ from dite_eq_right e]
    exact Row.erase
  refine ⟨_,assemble_thinning a,?_⟩
  funext x
  rw [Function.comp_apply,assemble_sample a]
  simp only [M,dite_eq_left rfl]

namespace Density
variable (D : Density)

theorem center_order (p : ℕ) [Fact p.Prime] (hn : 2 ≤ n) :
    ∃ E : P n → Set (Fin n → X p), ∃ v, Conditional ((D.model p).comp none) (D.group p) E v := by
  rcases hn.eq_or_lt with rfl|h
  · obtain ⟨A,hA⟩ := pair_domain (D.center_tau p)
    obtain ⟨r,m,d,_,i⟩ := D.center_statistic p
    exact order_of_domain hA (cuts_of_pair D.center_preserves m d i)
  exact conditional_order D.center_preserves (D.center_statistic p) h

theorem center_rule (p : ℕ) [Fact p.Prime] (hn : 2 ≤ n) {v : Fin n → ℝ}
    (hv : ∀ i, 0 ≤ v i) (tv : ∑ i, v i = 1) :
    ∃ U, Row (D.group p) U ∧ Realizes ((D.model p).comp none) v U := by
  obtain ⟨_,_,o⟩ := D.center_order p hn
  have s := extend_schedule hv tv
  exact ⟨_,serve_row o s,realizes_of_deliver s (serve_law o s)⟩

end Density

end EquivariantThinning.Tori.Late.Cycle
