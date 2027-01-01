module

public import CubeUniform

@[expose] public section

/-!
# Symmetric pair statistics and the two-coordinate cut property
-/
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace EquivariantThinning
namespace Cube

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} [IsProbabilityMeasure ν]
variable {G : Set (S ≃ᵐ S)} {z : (Fin 2 → S) → ℝ}

abbrev duo (p : S × S) := MeasurableEquiv.finTwoArrow.symm p

lemma duo_fresh_second (x b u v : S) :
    firstFresh 1 (duo (x,b),duo (u,v)) = duo (x,v) := by
  apply MeasurableEquiv.finTwoArrow.injective
  rw [MeasurableEquiv.finTwoArrow_apply]
  apply Prod.ext
  · exact fresh_neq (by decide : (0:Fin 2) ≠ 1) _ _
  · exact fresh_eq (1:Fin 2) (duo (x,b)) (duo (u,v))

lemma duo_fresh_first (b x u v : S) :
    firstFresh 0 (duo (b,x),duo (u,v)) = duo (u,x) := by
  apply MeasurableEquiv.finTwoArrow.injective
  rw [MeasurableEquiv.finTwoArrow_apply]
  apply Prod.ext
  · exact fresh_eq (0:Fin 2) (duo (b,x)) (duo (u,v))
  · exact fresh_neq (by decide : (1:Fin 2) ≠ 0) _ _

def symCode (z : (Fin 2 → S) → ℝ) (p : S × S) :=
  min (z (duo p)) (z (duo p.swap))

lemma symCode_diffuse (hd : DiffuseCode (fun _ => ν) z) :
    Boxes.Diffuse ν (symCode z) := by
  have mp : MeasurePreserving duo (ν.prod ν) (Measure.pi fun _ => ν) :=
    (measurePreserving_finTwoArrow ν).symm _
  have sw : MeasurePreserving Prod.swap (ν.prod ν) (ν.prod ν) :=
    Measure.measurePreserving_swap
  have a := Measure.ae_ae_of_ae_prod (mp.quasiMeasurePreserving.ae (hd 1))
  have b := Measure.ae_ae_of_ae_prod ((mp.comp sw).quasiMeasurePreserving.ae (hd 0))
  filter_upwards [a,b] with x hx hy
  obtain ⟨d,h1⟩ := (show ∀ᵐ d ∂ν, ∀ t : ℝ, ∀ᵐ y ∂Measure.pi (fun _ => ν),
    z (firstFresh 1 (duo (x,d),y)) ≠ t from hx).exists
  obtain ⟨e,h0⟩ := (show ∀ᵐ e ∂ν, ∀ t : ℝ, ∀ᵐ y ∂Measure.pi (fun _ => ν),
    z (firstFresh 0 (duo (e,x),y)) ≠ t from hy).exists
  intro t
  have h := Measure.ae_ae_of_ae_prod ((mp.comp sw).quasiMeasurePreserving.ae (h1 t))
  have k := Measure.ae_ae_of_ae_prod (mp.quasiMeasurePreserving.ae (h0 t))
  filter_upwards [h,k] with y h' k'
  obtain ⟨u,hu⟩ := h'.exists
  obtain ⟨v,hv⟩ := k'.exists
  change z (firstFresh 1 (duo (x,d),duo (u,y))) ≠ t at hu
  change z (firstFresh 0 (duo (e,x),duo (y,v))) ≠ t at hv
  rw [duo_fresh_second] at hu
  rw [duo_fresh_first] at hv
  intro he
  change min (z (duo (x,y))) (z (duo (y,x))) = t at he
  rcases min_choice (z (duo (x,y))) (z (duo (y,x))) with l|l
  · exact hu (l.symm.trans he)
  · exact hv (l.symm.trans he)

lemma duo_move (g : S ≃ᵐ S) (x y : S) : duo (g x,g y) = move g (duo (x,y)) := by
  apply MeasurableEquiv.finTwoArrow.injective
  rfl

/-- Condition (D) is necessary as well as sufficient for the pair cut property. -/
theorem pair_cuts_iff_statistic (hG : ∀ g ∈ G, MeasurePreserving g ν ν) :
    Cuts (fun _ : Fin 2 => ν) G ↔
    ∃ r : S × S → ℝ, Measurable r ∧ Boxes.Diffuse ν r ∧
      (∀ x y, r (x,y) = r (y,x)) ∧ (∀ g ∈ G, ∀ x y, r (g x,g y) = r (x,y)) := by
  constructor
  · intro hc
    obtain ⟨z,mz,sz,hz⟩ := (cuts_iff_code (fun g hg _ => hG g hg)).mp hc
    have m : Measurable (z ∘ duo) := mz.comp MeasurableEquiv.finTwoArrow.symm.measurable
    refine ⟨symCode z,m.min (m.comp measurable_swap),symCode_diffuse hz,
      fun _ _ => min_comm _ _,?_⟩
    intro g hg x y
    simp only [symCode,Prod.swap_prod_mk,duo_move,sz g hg]
  · rintro ⟨r,mr,hr,_,sr⟩
    exact cuts_of_pair hG mr hr sr

end Cube
end EquivariantThinning
