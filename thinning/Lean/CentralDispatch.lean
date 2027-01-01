module

public import CentralQuota

@[expose] public section

/-!
# Dispatching the marked central deletion according to the observed count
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

def stage (C : Cloud (X p)) := (D.core C).card - 1

lemma stage_eq (C : Cloud (X p)) : D.stage C = D.shape C none - 1 := rfl

lemma stage_move {g : X p ≃ᵐ X p} (h : g ∈ D.group p) (C : Cloud (X p)) :
    D.stage (C.move g) = D.stage C := by
  rw [stage,stage,(D.core_valid p).equiv _ h,card_move]

lemma stage_meas (p : ℕ) [Fact p.Prime] : Measurable (D.stage (p := p)) :=
  (measurable_of_countable (fun n : ℕ => n-1)).comp (measurable_card.comp (D.core_meas p))

lemma dispatch_meas {Y : Type*} [MeasurableSpace Y] (f : ℕ → Cloud (X p) → Y)
    (m : ∀ n, Measurable (f n)) (d : Y) :
    Measurable (fun C => f (D.stage C) C) := by
  let A (i : ℕ) := {C : Cloud (X p) | D.stage C = i}
  have u : UniqueCell A := fun _ _ _ x y => Eq.trans (Eq.symm x) y
  have e : (fun C => f (D.stage C) C) = patch A f d :=
    funext fun C => (patch_on u f d (show C ∈ A (D.stage C) from rfl)).symm
  rw [e]
  exact patch_meas u (fun _ => measurableSet_eq_fun (D.stage_meas _) measurable_const) m _

lemma dispatch_ok (f : ℕ → Cloud (X p) → Cloud (X p)) (h : ∀ i, Thinning (D.group p) (f i)) :
    Thinning (D.group p) (fun C => f (D.stage C) C) := by
  refine ⟨D.dispatch_meas _ (fun _ => (h _).meas) ∅,fun _ => (h _).sub _,?_⟩
  intro g u C
  rw [D.stage_move u,(h _).equiv _ u]

def remove (C : Cloud (X p)) := (D.guide p (D.stage C)).remove C
def pickCenter (C : Cloud (X p)) := (D.guide p (D.stage C)).one C
def coin (C : Cloud (X p)) := (D.guide p (D.stage C)).coin C

lemma remove_ok (p : ℕ) [Fact p.Prime] : Thinning (D.group p) D.remove :=
  D.dispatch_ok (fun i => (D.guide p i).remove) (fun _ => (D.guide p _).remove_ok)

lemma center_ok (p : ℕ) [Fact p.Prime] : Thinning (D.group p) D.pickCenter :=
  D.dispatch_ok (fun i => (D.guide p i).one) (fun _ => (D.guide p _).one_ok)

lemma coin_meas (p : ℕ) [Fact p.Prime] : Measurable (D.coin (p := p)) :=
  D.dispatch_meas (fun i => (D.guide p i).coin) (fun _ => (D.guide p _).coin_meas) 0

lemma coin_move {g : X p ≃ᵐ X p} (h : g ∈ D.group p) (C : Cloud (X p)) :
    D.coin (C.move g) = D.coin C := by
  rw [coin,D.stage_move h,(D.guide p _).coin_inv _ h]
  rfl

lemma center_only (C : Cloud (X p)) : D.pickCenter C ⊆ D.core C := (D.guide p _).only _

lemma pick_valid (z : Vec p) (h : 0 < z none) :
    ∀ᵐ C ∂D.conditionalLaw z, (D.pickCenter C).card = 1 := by
  filter_upwards [D.conditional_shape z,
    (D.guide p (z none - 1)).single z (Nat.sub_add_cancel h).symm] with C e t
  rwa [pickCenter,D.stage_eq,e]

lemma cut_joint (z : Vec p) (h : 1 ≤ CircleRows.length z) (t : ℝ) (u : t ∈ Icc (0:ℝ) 1)
    {B : Set (Cloud (X p))} (m : MeasurableSet B) :
    (D.conditionalLaw (plus z)).real ({C | D.coin C < t} ∩ D.remove ⁻¹' B) =
      t * (D.conditionalLaw z).real B := by
  rw [← (D.guide p (z none)).joint z rfl h t u _ m]
  apply measureReal_congr
  filter_upwards [D.conditional_shape (plus z)] with C e
  simp only [mem_inter_iff,mem_preimage,mem_ofPred_eq,coin,remove]
  rw [show D.stage C = z none by rw [D.stage_eq,e,plus_none,Nat.add_sub_cancel]]

def active (z : Vec p) := 2 ≤ CircleRows.length z ∧ 0 < z none

def doublet (z : Vec p) := CircleRows.length z = 2 ∧ z none = 1

lemma active_plus (z : Vec p) : active (plus z) ↔ 1 ≤ CircleRows.length z := by
  rw [active,length_add,plus_none]
  omega

lemma cut_law (z : Vec p) (h : active z) (t : ℝ) (u : t ∈ Icc (0:ℝ) 1) :
    (D.conditionalLaw z).real {C | D.coin C < t} = t := by
  obtain ⟨y,rfl⟩ := (plus_range z).mpr h.2
  simpa only [preimage_univ,inter_univ,probReal_univ,mul_one] using
    D.cut_joint y ((active_plus _).mp h) t u MeasurableSet.univ

end Density
end EquivariantThinning.Tori.Late.Cycle
