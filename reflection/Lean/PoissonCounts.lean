module

public import ForwardPoisson

@[expose] public section

/-! # Counting points in an arbitrary bounded Borel set -/
open MeasureTheory Set Filter Function
open scoped ENNReal Topology
noncomputable section
namespace RenewalSymmetry.Poisson

open Hazard


open Palm Palm.Config

/-- For a bounded set this is the ordinary number of points in the set. -/
def countIn (A : Set ℝ) (X : Config) := (X.pts ∩ A).ncard

def back (s : ℝ) (A : Set ℝ) := (fun t => t+s) ⁻¹' A

variable {s T : ℝ} {A : Set ℝ}

lemma back_meas (h : MeasurableSet A) (s : ℝ) : MeasurableSet (back s A) :=
  (measurable_id.add measurable_const) h

lemma back_size (s : ℝ) (A : Set ℝ) :
    volume.real (back s A) = volume.real A := by
  rw [Measure.real,back,measure_preimage_add_right]
  rfl

lemma back_subset (h : A ⊆ Ioc s (s+T)) : back s A ⊆ Icc 0 T := by
  intro t ht
  have e : s < t+s ∧ t+s ≤ s+T := h ht
  constructor <;> linarith

lemma window_count (h : A ⊆ Ioc s (s+T)) (x : Config) :
    Packet.count (back s A) (window 0 T (move s x)) = countIn A x := by
  classical
  let c := (window 0 T (move s x)).pts.filter (· ∈ back s A)
  have e : x.pts ∩ A = ↑(c.image (fun t => t+s)) := by
    ext t
    rw [Finset.mem_coe,Finset.mem_image]
    constructor
    · rintro ⟨p,q⟩
      have v := h q
      rw [mem_Ioc] at v
      refine ⟨t-s,?_,sub_add_cancel _ _⟩
      change t-s ∈ (window 0 T (move s x)).pts.filter (· ∈ back s A)
      rw [Finset.mem_filter,mem_window]
      change ((t-s+s ∈ x.pts ∧ t-s ∈ Ioc 0 T) ∧ t-s+s ∈ A)
      rw [sub_add_cancel]
      exact ⟨⟨p,by rw [mem_Ioc];constructor <;> linarith⟩,q⟩
    rintro ⟨u,hu,rfl⟩
    obtain ⟨p,q⟩ := Finset.mem_filter.mp hu
    exact ⟨(mem_window.mp p).1,q⟩
  rw [countIn,e,Set.ncard_coe_finset,Finset.card_image_of_injective _ (fun _ _ e => add_right_cancel e)]
  rfl

lemma enclose {ι : Type*} [Finite ι] {B : ι → Set ℝ}
    (b : ∀ i, Bornology.IsBounded (B i)) :
    ∃ s T : ℝ, 0 ≤ T ∧ ∀ i, B i ⊆ Ioc s (s+T) := by
  let U := ⋃ i, B i
  have m : Bornology.IsBounded U := Bornology.isBounded_iUnion.mpr b
  let s := sInf U - 1
  refine ⟨s,max 0 (sSup U - s),le_max_left _ _,?_⟩
  intro i t ht
  have e : t ∈ Icc (sInf U) (sSup U) :=
    m.subset_Icc_sInf_sSup (mem_iUnion.mpr ⟨i,ht⟩)
  have v := le_max_right (0:ℝ) (sSup U - s)
  exact ⟨(sub_lt_self _ zero_lt_one).trans_le e.1,e.2.trans (by linarith)⟩

lemma countIn_meas (m : MeasurableSet A) (b : Bornology.IsBounded A) :
    Measurable (countIn A) := by
  obtain ⟨s,T,_,u⟩ := enclose (B := fun _ : Unit => A) fun _ => b
  rw [show countIn A = (fun x => Packet.count (back s A) (window 0 T (move s x))) from
    (funext (window_count (u ()))).symm]
  exact (Packet.measurable_count (back_meas m s)).comp ((window_meas 0 T).comp (move_meas s))

end RenewalSymmetry.Poisson
