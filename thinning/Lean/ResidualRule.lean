module

public import CircleBands

@[expose] public section

/-!
# The residual alternatives as genuine thinnings supported on the high-count rows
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

open TV Counts CircleRows Pair Bands

variable [StandardBorelSpace S] {a b x : ℝ}

def ResidualRule (a b x : ℝ) : Prop := ∃ T : Cloud S → Cloud S,
  Thinning F.G T ∧ (∀ C, C.card < 3 → T C = ∅) ∧
    ∀ B, MeasurableSet B → ∅ ∉ B →
      (process F.law (pois a)).real (T ⁻¹' B) =
        (process F.law (pois b)).real (largeSet B) + x * F.law.real (single ⁻¹' B)

theorem residual_route (o : F.LocalOrders) (w : F.EqualWeights)
    (l : Low (Fintype.card I) a b) {s : (I → ℕ) → I → ℝ}
    (p : ∀ i, HasSum (fun z => s z i) (x / Fintype.card I))
    (c : ∀ z, Charge a b z (s z)) (u : ∀ z, length z < 3 → s z = 0) :
    F.ResidualRule a b x := by
  have r (z) : ∃ K, F.Correct a b z (s z) K ∧ (length z < 3 → K = fun _ => ∅) := by
    by_cases hz : length z < 3
    · refine ⟨_,⟨F.empty_rule,fun B _ e => ?_⟩,fun _ => rfl⟩
      have q : z ∉ range Rounding.reserved :=
        by rintro ⟨y,rfl⟩; exact hz.not_ge (reserved_large y)
      rw [F.high_off b B q,u z hz]
      simp [earns,e]
    obtain ⟨K,h⟩ := F.row_rule o l (c z)
    exact ⟨K,h,fun t => (hz t).elim⟩
  choose K h k using r
  have t := F.vector_thinning (F.dispatch_rule (fun z => (h z).1))
  refine ⟨_,t,?_,fun B mB no => ?_⟩
  · intro C hc
    rw [Function.comp_apply,dispatch,k _ (by rw [F.card_parts]; exact hc)]
  · have low : HasSum (fun z => F.earns (s z) B) (x * F.law.real (single ⁻¹' B)) := by
      rw [F.law_real (mB.preimage measurable_single),Finset.mul_sum]
      apply hasSum_sum (f := fun i z => s z i * (F.comp i).real (single ⁻¹' B))
      intro i _
      rw [← mul_assoc,w i,mul_one_div]
      exact (p i).mul_right _
    exact (F.dispatched_mass w l.pos.le mB (fun z => (h z).1)).unique
      (((F.high_sum w l.nonneg mB).add low).congr_fun fun z => (h z).2 B mB no)

theorem residual_rules (o : F.LocalOrders) (w : F.EqualWeights) (l : Low (Fintype.card I) a b) :
    F.ResidualRule a b 0 ∧ F.ResidualRule a b (Bands.residual a b) := by
  obtain ⟨s,r⟩ := balanced_rows l (F.counts_tail w l.pos.le 3) (F.counts_tail w l.nonneg 2)
  exact ⟨F.residual_route (s := 0) o w l (fun i => by simp) l.no_charge (fun _ _ => rfl),
    F.residual_route o w l r.columns (r.valid l) r.small⟩

end Family

namespace Circles
open TV Bands

/-- Lemma 9.4, including the two measurable alternatives. -/
theorem residual_rules {m : ℕ} {a b : ℝ} (hm : 2 ≤ m) (ha : 0 < a) (l : a ≤ 1 / m)
    (hb : 0 ≤ b) (u : b ≤ U a) :
    0 ≤ Bands.residual a b ∧ Bands.residual a b < samePairs m a ∧
      (equal hm).ResidualRule a b 0 ∧ (equal hm).ResidualRule a b (Bands.residual a b) :=
  ⟨residual_nonneg ha.le (small hm l) hb u,residual_lt hm ha l hb,
    (equal hm).residual_rules (orders hm) (weights_eq hm) ⟨by simpa using hm,ha,
      by simpa only [Fintype.card_fin] using l,hb,u⟩⟩

end Circles
end Tori
end EquivariantThinning
