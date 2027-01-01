module

public import OrderCut
public import ProductRows
public import RepeatedLabel

@[expose] public section

/-!
# Independent insertion of a marked thinning in a single component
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

open scoped ENNReal
open Rounding

omit [Fintype I] in
def changed (i : I) (T : Cloud S → Cloud S) (X : I → Cloud S) (j : I) :=
  if j = i then T (X j) else X j

omit [Fintype I] in
lemma change_meas (i : I) {T : Cloud S → Cloud S} (h : Measurable T) :
    Measurable (changed i T) := by
  refine Measurable.of_eval fun j => ?_
  by_cases e : j = i
  · simp only [changed,e,ite_true]
    exact h.comp (measurable_pi_apply _)
  · simp only [changed,e,ite_false]
    exact measurable_pi_apply _

variable [StandardBorelSpace S]

theorem conditional_cut (z : I → ℕ) (i : I) {T : Cloud S → Cloud S} {U : Cloud S → ℝ}
    {D : Set ℝ} (t : Measurable T) (u : Measurable U) (d : MeasurableSet D)
    (e : (F.positions i (z i + 1)).map (fun x => (T x,U x)) =
      (F.positions i (z i)).prod unitLaw) :
    ((F.conditional (duplicate z i)).restrict ((U ∘ Function.eval i) ⁻¹' D)).map
      (changed i T) = unitLaw D • F.conditional z := by
  let W (j : I) := if j = i then U ⁻¹' D else univ
  let f (j : I) := if j = i then T else id
  let c (j : I) := if j = i then unitLaw D else 1
  let M (j : I) := (F.positions j (duplicate z i j)).restrict (W j)
  have mf (j : I) : Measurable (f j) := by
    unfold f
    split
    · exact t
    · exact measurable_id
  have q (j : I) : (M j).map (f j) = c j • F.positions j (z j) := by
    by_cases h : j = i
    · subst j
      ext B mB
      simp only [M,W,f,c,duplicate,ite_true]
      have a := congrArg (fun ν : Measure (Cloud S × ℝ) => ν (B ×ˢ D)) e
      change Measure.map _ _ (B ×ˢ D) = Measure.prod _ _ (B ×ˢ D) at a
      rw [Measure.map_apply (t.prodMk u) (mB.prod d),Measure.prod_prod] at a
      rw [Measure.map_apply t mB,Measure.restrict_apply (mB.preimage t),smul_apply,
        smul_eq_mul,mul_comm]
      exact a
    · simp [M,W,f,c,duplicate,h]
  have w : ((U ∘ Function.eval i) ⁻¹' D : Set (I → Cloud S)) = univ.pi W := by
    ext X
    simp only [mem_preimage,Function.comp_apply,Function.eval,mem_univ_pi]
    constructor
    · intro h j
      by_cases e : j = i
      · subst j
        exact (show X i ∈ W i by simpa [W] using h)
      · simp [W,e]
    · intro p
      simpa [W] using p i
  have eq : changed i T = fun X j => f j (X j) := by
    funext X j
    by_cases e : j = i <;> simp [changed,f,e]
  rw [eq,conditional,w,Measure.restrict_pi_pi,Measure.pi_map_pi
    (μ := M) (fun j => (mf j).aemeasurable)]
  apply Measure.pi_eq
  intro A _
  simp only [q,smul_apply,smul_eq_mul,conditional,Measure.pi_pi,Finset.prod_mul_distrib]
  simp [c]

theorem cut_real (z : I → ℕ) (i : I) {T : Cloud S → Cloud S} {U : Cloud S → ℝ}
    {D : Set ℝ} {A : Set (I → Cloud S)} (t : Measurable T) (u : Measurable U)
    (d : MeasurableSet D) (ma : MeasurableSet A)
    (e : (F.positions i (z i + 1)).map (fun x => (T x,U x)) =
      (F.positions i (z i)).prod unitLaw) :
    (F.conditional (duplicate z i)).real
      ((U ∘ Function.eval i) ⁻¹' D ∩ changed i T ⁻¹' A) =
      unitLaw.real D * (F.conditional z).real A := by
  have q := congrArg (fun μ : Measure (I → Cloud S) => μ.real A) (F.conditional_cut z i t u d e)
  rw [inter_comm]
  simpa only [measureReal_def,Measure.map_apply (change_meas i t) ma,
    Measure.restrict_apply (ma.preimage (change_meas i t)),smul_apply,smul_eq_mul,
    ENNReal.toReal_mul] using q

end Family
end Tori
end EquivariantThinning
