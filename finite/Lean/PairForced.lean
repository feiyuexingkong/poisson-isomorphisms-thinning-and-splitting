module

public import PairModel
public import Goodman

@[expose] public section

/-! # The endpoint event and the forced count law -/
open MeasureTheory Set Filter Function IIDCloud PoissonGroups EquivariantThinning.Cube
open UniversalPoisson.Codes
noncomputable section
namespace FinitePoissonSplitting
namespace Pairs
open Roles Trial



variable {S : Type*} [MeasurableSpace S] {ν : Measure S} {p : ℝ}
    {F G : Cloud S → Cloud S} {U : Set (Cloud S)}

def keeps (F : Cloud S → Cloud S) := sizeSet S 2 ∩ F ⁻¹' sizeSet S 2

lemma keeps_meas (mf : Measurable F) : MeasurableSet (keeps F) :=
  (size_meas _ _).inter (mf (size_meas _ _))

variable [MeasurableEq S]

def graph (mf : Measurable F) : Graph S where
  edge x y := hit (keeps F) (sample ![x,y])
  meas := (score_meas (keeps_meas mf)).comp (one_edge measurable_fst measurable_snd)
  symm x y := congrArg (hit (keeps F)) (rev2 x y)
  binary x y := by
    by_cases e : sample ![x,y] ∈ keeps F <;> simp [hit,e]

lemma graph_pair (mf : Measurable F) (z : Tuple S 2) :
    (graph mf).paired z = score (keeps F) z := by
  change score (keeps F) ![z 0,z 1] = _
  rw [two_eta]

lemma chance_it (ν : Measure S) [IsProbabilityMeasure ν] (mf : Measurable F)
    (hu : MeasurableSet U) (n : ℕ) :
    Integrable (fun z => hit U (F (sample z))) (iid ν n) :=
  EquivariantThinning.Boxes.int_bdd
    ((hit_meas hu).comp (mf.comp measurable_sample)) fun _ => hit_norm _ _

variable [IsProbabilityMeasure ν] [NullSingletonClass ν]

lemma support_three {a b : ℕ} {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (h : Range p) (mf : Measurable F)
    (e : CountLaw ((input ν p).map F) (blend ν a b r)) :
    ∀ᵐ z ∂iid ν 3, (F (sample z)).card = a ∨ (F (sample z)).card = b := by
  have all (i : ℕ) : ∀ᵐ z ∂iid ν 3,
      (F (sample z)).card = i → i = a ∨ i = b := by
    by_cases hi : i = a ∨ i = b
    · exact ae_of_all _ fun _ _ => hi
    have eq := e i
    rw [input_real h mf (size_meas _ _),blend_count ν hr hr' i,
      ite_eq_right (Ne.symm (not_or.mp hi).1),ite_eq_right (Ne.symm (not_or.mp hi).2),
      mul_zero,mul_zero,add_zero] at eq
    have pos (n : ℕ) : 0 ≤ chanceOf ν F (sizeSet S i) n :=
      integral_nonneg fun _ => (hit_bounds _ _).1
    have z : chanceOf ν F (sizeSet S i) 3 = 0 := by
      by_contra a
      have b := mul_pos (sub_pos.mpr h.high) (lt_of_le_of_ne (pos 3) (Ne.symm a))
      linarith [mul_nonneg h.pos.le (pos 2)]
    have u := (integral_eq_zero_iff_of_nonneg (fun _ => (hit_bounds _ _).1)
      (chance_it ν mf (size_meas S i) 3)).mp z
    filter_upwards [u] with x hx
    intro he
    have zz : hit (sizeSet S i) (F (sample x)) = 0 := hx
    simp [hit,sizeSet,he] at zz
  filter_upwards [ae_all_iff.mpr all] with z hz
  exact hz _ rfl

namespace CountSplit
variable (C : CountSplit ν p F G)
include C

lemma triple (h : Range p) : ∀ᵐ x ∂iid ν 3, (F (sample x)).card = 2 := by
  have a := support_three h.pos.le h.high.le h C.left C.first
  have b := support_three h.blo h.bhi h C.right C.second
  filter_upwards [a,b,ae_injective ν 3] with x hx hy hi
  have q := C.card (sample x)
  rw [card_sample hi] at q
  omega

lemma density_eq (h : Range p) : (graph C.left).density ν = rho p := by
  have e := C.first 2
  rw [input_real h C.left (size_meas _ _),targetA,blend_count ν h.pos.le h.high.le] at e
  have a : chanceOf ν F (sizeSet S 2) 3 = 1 := by
    have k : (fun z => hit (sizeSet S 2) (F (sample z))) =ᵐ[iid ν 3] fun _ => (1:ℝ) :=
      (C.triple h).mono fun _ hz => Set.indicator_of_mem hz _
    rw [chanceOf,integral_congr_ae k]
    simp
  have b : chanceOf ν F (sizeSet S 2) 2 = (graph C.left).density ν := by
    apply integral_congr_ae
    filter_upwards [ae_injective ν 2] with z hz
    change hit _ _ = (graph C.left).paired z
    rw [graph_pair]
    by_cases u : (F (sample z)).card = 2 <;>
      simp [keeps,hit,score,Set.indicator,sizeSet,card_sample hz,u]
  rw [a,b] at e
  norm_num at e
  rw [rho,eq_div_iff h.pos.ne']
  linarith

end CountSplit

end Pairs
end FinitePoissonSplitting
