module

public import ReplaceLaw

@[expose] public section

/-!
# A measurable modular sum over mixed pairs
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

def displacement (x y : X p) := value x ((label y).getD 0) - value y ((label y).getD 0)

def relative (C : Cloud (X p)) :=
  ∑ x ∈ (D.core C).pts, ∑ y ∈ (D.outside C).pts, displacement x y

lemma displacement_meas : Measurable (fun q : X p × X p => displacement q.1 q.2) := by
  have u : Measurable fun q : X p × X p => (label q.2).getD 0 :=
    (measurable_of_countable (fun y : L p => y.getD 0)).comp ((Coordinates.label_meas J).comp measurable_snd)
  let f (i : ZMod p) := fun q : X p × X p => value q.1 i - value q.2 i
  have m (i) : Measurable (f i) :=
    ((measurable_pi_apply i).comp ((Coordinates.value_meas J).comp measurable_fst)).sub
      ((measurable_pi_apply i).comp ((Coordinates.value_meas J).comp measurable_snd))
  let A := fun i => {q : X p × X p | (label q.2).getD 0 = i}
  have v : UniqueCell A := fun _ _ _ x y => Eq.trans (Eq.symm x) y
  have e : (fun q : X p × X p => displacement q.1 q.2) = patch A f 0 := funext fun q =>
    (patch_on v f 0 (show q ∈ A ((label q.2).getD 0) from rfl)).symm
  rw [e]
  exact patch_meas v (fun _ => measurableSet_eq_fun u measurable_const) m _

lemma relative_meas (p : ℕ) [Fact p.Prime] : Measurable (D.relative (p := p)) := by
  apply IIDCloud.measurable_iff.mpr
  intro n
  let f (x : Fin n → X p) := ∑ i, if label (x i) = none then
    ∑ j, if label (x j) ≠ none then displacement (x i) (x j) else 0 else 0
  have m (i : Fin n) : MeasurableSet {x : Fin n → X p | label (x i) = none} :=
    ((D.model p).fibre none).preimage (measurable_pi_apply _)
  have mf : Measurable f := Finset.measurable_sum _ fun i _ =>
    Measurable.ite (m i) (Finset.measurable_sum _ fun j _ =>
      Measurable.ite (m j).compl ((displacement_meas (p := p)).comp
        ((measurable_pi_apply (X := fun _ : Fin n => X p) i).prodMk (measurable_pi_apply j))) measurable_const) measurable_const
  have e : D.relative ∘ sample (n := n) =
      {x : Fin n → X p | Function.Injective x}.piecewise f (fun _ => 0) := by
    funext x
    simp only [Set.piecewise,mem_ofPred_eq,Function.comp_apply,relative]
    have u : (D.core (sample x)).pts = (sample x).pts.filter fun z => label z = none := by
      ext z
      rw [D.mem_core,Finset.mem_filter]
    have t : (D.outside (sample x)).pts = (sample x).pts.filter fun z => label z ≠ none := by
      ext z
      rw [D.mem_outside,Finset.mem_filter]
    rw [u,t]
    by_cases h : Function.Injective x
    · have z (u : X p → UnitAddCircle) :
          ∑ y ∈ (sample x).pts, u y = ∑ i, u (x i) := by
        symm
        exact Finset.sum_bij (fun i _ => x i) (fun _ _ => (mem_sample h).mpr ⟨_,rfl⟩)
          (fun _ _ _ _ e => h e) (fun y hy => by
            obtain ⟨i,rfl⟩ := (mem_sample h).mp hy
            exact ⟨i,Finset.mem_univ _,rfl⟩) (fun _ _ => rfl)
      simp only [ite_eq_left h,Finset.sum_filter,z,f]
    simp [sample,h]
  rw [e]
  exact Measurable.piecewise measurable_injective mf measurable_const

lemma displacement_inv {x y : X p} (hx : label x = none) (hy : label y ≠ none)
    {g : X p ≃ᵐ X p} (h : g ∈ D.group p) : displacement (g x) (g y) = displacement x y := by
  obtain ⟨k,_,⟨z,rfl⟩,rfl⟩ := h
  obtain ⟨i,hi⟩ := Option.ne_none_iff_exists'.mp hy
  change displacement (rot k (translate z x)) (rot k (translate z y)) = _
  have t : label (rot k (translate z y)) = some (k+i) := by
    rw [show label (rot k (translate z y)) = shift k (label y) from rfl,hi,shift_some]
  rw [displacement,displacement,t,hi]
  change value (translate z x) (-k+(k+i)) - value (translate z y) (-k+(k+i)) = value x i - value y i
  rw [neg_add_cancel_left,shift_on _ _ _ (by simp [hx,J]),shift_on _ _ _ (by simp [hi,J]),
    add_sub_add_right_eq_sub]

lemma relative_inv {g : X p ≃ᵐ X p} (h : g ∈ D.group p) (C : Cloud (X p)) :
    D.relative (C.move g) = D.relative C := by
  rw [relative,relative,(D.core_valid p).equiv _ h,(D.outside_valid p).equiv _ h]
  simp only [Cloud.move,Finset.sum_map]
  refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
  exact D.displacement_inv ((D.mem_core C x).mp hx).2 ((D.mem_outside C y).mp hy).2 h

end Density
end EquivariantThinning.Tori.Late.Cycle
