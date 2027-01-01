module

public import DeletedUniform

@[expose] public section

/-!
# Pointwise descent of both outputs to unordered configurations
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

namespace Source

variable {F} {m : ℕ} (R : F.Source m)

variable [StandardBorelSpace S]

def onCloud (a : Cloud S) : Cloud S × ℝ :=
  if h : a.card = m + 1 then
    let x := enum (⟨a,h⟩ : Class S (m+1))
    (R.eraseOne x,R.V x)
  else (∅,0)

lemma onCloud_sample (x : Fin (m+1) → S) :
    R.onCloud (sample x) = (R.eraseOne x,R.V x) := by
  by_cases p : Function.Injective x
  · let a : Class S (m+1) := ⟨sample x,card_sample p⟩
    obtain ⟨π,e⟩ := perm_of_sample_eq p (enum_inj a) (enum_sample a).symm
    rw [onCloud,dite_eq_left (card_sample p)]
    change (R.eraseOne (enum a),R.V (enum a)) = _
    rw [e,R.erase_row.labels,R.V_label]
  · have e : R.V x = 0 := le_antisymm
      (le_of_not_gt (fun h => p (R.Y_kept h).1)) (R.unit x).1
    have q : (sample x).card ≠ m + 1 := by simp [sample,p,Cloud.card]
    simp [onCloud,q,eraseOne,e]

lemma onCloud_other {n : ℕ} (h : n ≠ m+1) (x : Fin n → S) :
    R.onCloud (sample x) = (∅,0) := by
  have q : (sample x).card ≠ m + 1 := by
    by_cases a : Function.Injective x
    · rwa [card_sample a]
    · simp [sample,a,Cloud.card]
  rw [onCloud,dite_eq_right q]

lemma onCloud_meas : Measurable R.onCloud := by
  apply IIDCloud.measurable_iff.mpr
  intro n
  by_cases h : n = m+1
  · subst n
    rw [show R.onCloud ∘ sample (n := m+1) = fun x => (R.eraseOne x,R.V x) from
      funext R.onCloud_sample]
    exact R.erase_row.meas.prodMk R.V_meas
  · rw [show R.onCloud ∘ sample (n := n) = fun _ => (∅,0) from funext (R.onCloud_other h)]
    exact measurable_const

lemma onCloud_stable (g) (hg : g ∈ F.G) (a : Cloud S) :
    R.onCloud (a.move g) = ((R.onCloud a).1.move g,(R.onCloud a).2) := by
  suffices ∀ n (x : Fin n → S),
      R.onCloud ((sample x).move g) =
        ((R.onCloud (sample x)).1.move g,(R.onCloud (sample x)).2) by
    have q := this _ (enum (⟨a,rfl⟩ : Class S a.card))
    rwa [enum_sample] at q
  intro n x
  rw [← move_sample]
  by_cases h : n = m+1
  · subst n
    rw [R.onCloud_sample,R.onCloud_sample,R.erase_row.equiv g hg]
    exact Prod.ext rfl (R.V_stable g hg _)
  · rw [R.onCloud_other h,R.onCloud_other h]
    exact Prod.ext (move_empty _).symm rfl

theorem cloud_thinning : Thinning F.G (fun a => (R.onCloud a).1) := by
  refine ⟨measurable_fst.comp R.onCloud_meas,fun a => ?_,
    fun g hg a => congrArg Prod.fst (R.onCloud_stable g hg a)⟩
  by_cases h : a.card = m+1
  · rw [onCloud,dite_eq_left h]
    have p := R.erase_row.sub (enum (⟨a,h⟩ : Class S (m+1)))
    rwa [enum_sample] at p
  · rw [onCloud,dite_eq_right h]
    exact empty_subset _

theorem cloud_product :
    ((iid F.law (m+1)).map sample).map R.onCloud =
      ((iid F.law m).map sample).prod (volume.restrict (Ioc (0:ℝ) 1)) := by
  rw [Measure.map_map R.onCloud_meas measurable_sample,
    show R.onCloud ∘ sample (n := m+1) = fun x => (R.eraseOne x,R.V x) from funext R.onCloud_sample]
  exact R.unordered_product

end Source

end Family
end Tori
end EquivariantThinning
