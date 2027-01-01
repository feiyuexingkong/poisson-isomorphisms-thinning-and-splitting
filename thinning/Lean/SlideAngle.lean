module

public import RelativeAngle

@[expose] public section

/-!
# Changing just the central point rotates the angular coin
-/
open MeasureTheory Set Filter IIDCloud
open scoped Classical
noncomputable section
namespace EquivariantThinning.Tori.Late.Cycle
open Cube EquivariantThinning.Ordering Repair

variable {p n : ℕ} [Fact p.Prime] {S : Type*} [MeasurableSpace S]
open Family Counts TV CircleRows
namespace Density
variable (D : Density)

def slide (t : UnitAddCircle) (C : Cloud (X p)) :=
  D.replace (Cloud.move (translate fun _ => t)) C

lemma slide_preserving (z : Vec p) (t : UnitAddCircle) :
    MeasurePreserving (D.slide t) (D.conditionalLaw z) (D.conditionalLaw z) :=
  D.central_invariance z _

lemma outside_slide (t : UnitAddCircle) (C : Cloud (X p)) :
    D.outside (D.slide t C) = D.outside C := by
  ext x
  rw [D.mem_outside,D.mem_outside,slide,D.mem_replace]
  by_cases e : label x = none <;> simp [e]

lemma core_slide (t : UnitAddCircle) (C : Cloud (X p)) :
    D.core (D.slide t C) = (D.core C).move (translate fun _ => t) := by
  ext x
  obtain ⟨x,rfl⟩ := (translate (fun _ => t) (p := p)).surjective x
  rw [D.mem_core,slide,D.mem_replace]
  have e : label (translate (fun _ => t) x) = label x := rfl
  rw [e]
  by_cases b : label x = none <;> simp [b,Cloud.move,D.mem_core]

lemma relative_slide (t : UnitAddCircle) (C : Cloud (X p)) :
    D.relative (D.slide t C) =
      D.relative C + (D.core C).card • ((D.outside C).card • t) := by
  rw [relative,relative,D.core_slide,D.outside_slide]
  let g : X p ≃ᵐ X p := translate fun _ => t
  have e (x) (h : x ∈ (D.core C).pts) (y : X p) :
      displacement (g x) y = displacement x y + t := by
    have a := ((D.mem_core C x).mp h).2
    rw [displacement,displacement,shift_on _ _ _ (by simp [a,J])]
    abel
  simp only [Cloud.move,Finset.sum_map]
  rw [Cloud.card,Cloud.card,← Finset.sum_const,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [← Finset.sum_const,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun y _ => e x hx y

lemma divisible (n : ℕ) (h : 0 < n) (z : UnitAddCircle) :
    ∃ t : UnitAddCircle, n • t = z := by
  refine ⟨((turn z / n : ℝ) : UnitAddCircle),?_⟩
  rw [← AddCircle.coe_nsmul,nsmul_eq_mul,mul_div_cancel₀ _ (Nat.cast_pos.mpr h).ne',turn_back]

lemma shift_rel {z : Vec p} (u : z none = 1) (h : 2 ≤ CircleRows.length z)
    (t : UnitAddCircle) : ∃ v : UnitAddCircle, ∀ᵐ C ∂D.conditionalLaw z,
      D.relative (D.slide v C) = D.relative C + t := by
  obtain ⟨v,e⟩ := divisible (CircleRows.length z - 1) (by omega) t
  refine ⟨v,?_⟩
  filter_upwards [D.conditional_shape z] with C hC
  have c : (D.core C).card = 1 := by rw [D.core_shape,hC,u]
  have b : C.card = CircleRows.length z := by rw [← D.length_shape,hC]
  have o : (D.outside C).card = CircleRows.length z - 1 := by
    have := D.partition_card C
    omega
  rw [D.relative_slide,c,o,one_smul,e]

end Density
end EquivariantThinning.Tori.Late.Cycle
