module

public import SeedStrata

@[expose] public section

/-!
# Frames and seeds on the large strata

The extra uniform is only needed when the decision leaves at least
one point to the other side. Otherwise the token is constant.
-/

open MeasureTheory Set Filter Function IIDCloud EquivariantThinning.Cube
open UniversalPoisson.Codes FinitePoissonSplitting
open scoped ENNReal

noncomputable section
namespace PoissonGroups
namespace Binary

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} {G : Set (S ≃ᵐ S)}
  {n m : ℕ} {L : Side n}

namespace Guide

variable (B : Guide L m)

def see (k : Slot n) (x : Tuple S n) : Sight S m :=
  (sample (x ∘ L.port k),n,Sum.inr (x ∘ B.e))

lemma see_meas [MeasurableEq S] (k : Slot n) : Measurable (B.see (S := S) k) :=
  (measurable_sample.comp (proj_meas _)).prodMk
    (measurable_const.prodMk (measurable_inr.comp (proj_meas _)))

omit [MeasurableSpace S] in
lemma omits {k : Slot n} (lt : (L.size k).val < n) :
    ∃ i, ∀ x y : Tuple S n, (∀ j, j ≠ i → x j = y j) → B.see k x = B.see k y := by
  refine ⟨B.i,fun x y h => ?_⟩
  have a : x ∘ L.port k = y ∘ L.port k := funext fun j => h _ (B.proper k lt j)
  have b : x ∘ B.e = y ∘ B.e := funext fun j => h _ (B.away j)
  rw [see,see,a,b]

variable [StandardBorelSpace S] [IsProbabilityMeasure ν] [NullSingletonClass ν]

theorem refreshed (D : Decision ν G n (Slot n)) (k : Slot n)
    {u : Tuple S n → ℝ} (hu : Spare ν G (D.D k 1) u) :
    Refresh ν (((iid ν n).restrict (D.D k 1)).map
      (fun x => rebuild ν (B.see k x,u x))) := by
  by_cases lt : (L.size k).val < n
  · exact Refresh.of_joint (B.see_meas k) hu.meas
      (spare_joint hu (B.see_meas k) (B.omits lt))
  have inactive : ∀ᵐ x ∂(iid ν n).restrict (D.D k 1), ¬ active (B.see k x) := by
    filter_upwards [ae_restrict_of_ae (ae_injective ν n)] with x hx
    simp only [active,see,card_sample (hx.comp (L.port k).injective)]
    exact lt
  have eq : (fun x => rebuild ν (B.see k x,u x)) =ᵐ[(iid ν n).restrict (D.D k 1)]
      (fun x => (B.see k x,0,∅)) := by
    filter_upwards [inactive] with x hx
    exact Prod.ext rfl (ite_eq_right hx)
  rw [Measure.map_congr eq]
  exact Refresh.idle (B.see_meas k) inactive

theorem stage_with_seed (B : Guide L m) (hn : m < n) (D : Decision ν G n (Slot n))
    {u : Slot n → Tuple S n → ℝ} (hu : ∀ k, Spare ν G (D.D k 1) (u k))
    {d : LabelRule S n} (hd : Row G d) :
    ∃ R, Stage ν G m (D.respond L d) R ∧
      ∀ x, (R x).1.1.card < n → (R x).2.1 = D.select u (fun _ => 0) x := by
  let V (k : Slot n) (x : Tuple S n) : Report S m := rebuild ν (B.see k x,u k x)
  let r (x : Tuple S n) : Report S m := ((d x,n,Sum.inl ()),0,∅)
  have mv (k) : Measurable (V k) :=
    (rebuild_meas ν).comp ((B.see_meas k).prodMk (hu k).meas)
  have mr : Measurable r := (hd.meas.prodMk measurable_const).prodMk measurable_const
  refine ⟨D.select V r,⟨D.select_meas _ _ mv mr,D.select_labels _ _ ?_,?_,?_,?_,?_,?_⟩,?_⟩
  · intro π x
    simp [r,hd.labels]
  · intro g hg
    apply D.select_move V r g hg (carry g)
    · intro x
      simp [r,hd.equiv g hg,carry]
    · intro k x
      have h : u k (g ∘ x) = u k x := (hu k).stable g hg x
      change rebuild ν ((sample (g ∘ (x ∘ L.port k)),n,Sum.inr (g ∘ (x ∘ B.e))),_) =
        carry g (rebuild ν ((sample (x ∘ L.port k),n,Sum.inr (x ∘ B.e)),_))
      rw [h,move_sample,rebuild_move_large ν g _ hn]
  · intro x
    by_cases hx : x ∈ D.live
    · obtain ⟨k,π,hk⟩ := hx.2
      rw [D.select_on V r hx.1 hk,D.respond_on L d hx.1 hk]
      rfl
    rw [D.select_off V r hx,D.respond_off L d hx]
  · intro x
    by_cases hx : x ∈ D.live
    · obtain ⟨k,π,hk⟩ := hx.2
      rw [D.select_on V r hx.1 hk]
      rfl
    rw [D.select_off V r hx]
  · rw [map_select D V r mv mr]
    exact Refresh.sum fun k => B.refreshed D k (hu k)
  · intro P hP _
    have q (π : Perm n) : ∀ᵐ x ∂iid ν n, P (perm π x ∘ B.e) :=
      ((mp_proj ν B.e.injective).comp (mp_perm ν π)).quasiMeasurePreserving.ae hP
    filter_upwards [D.live_ae,ae_all_iff.mpr q] with x hx px
    obtain ⟨k,π,hk⟩ := hx.2
    rw [D.select_on V r hx.1 hk]
    exact ⟨_,rfl,px π⟩
  · intro x
    by_cases hx : x ∈ D.live
    · obtain ⟨k,π,hk⟩ := hx.2
      rw [D.select_on V r hx.1 hk,D.select_on u (fun _ => 0) hx.1 hk]
      intro lt
      change (B.see k (perm π x)).1.card < n at lt
      simp only [see] at lt
      simp only [V,rebuild,see,lt,hn.not_ge,↓reduceIte]
    rw [D.select_off V r hx,D.select_off u (fun _ => 0) hx]
    exact fun _ => rfl

theorem stage (B : Guide L m) (hn : m < n) (D : Decision ν G n (Slot n))
    {u : Slot n → Tuple S n → ℝ} (hu : ∀ k, Spare ν G (D.D k 1) (u k))
    {d : LabelRule S n} (hd : Row G d) :
    ∃ R, Stage ν G m (D.respond L d) R := by
  obtain ⟨R,h,_⟩ := B.stage_with_seed hn D hu hd
  exact ⟨R,h⟩

end Guide

end Binary
end PoissonGroups
