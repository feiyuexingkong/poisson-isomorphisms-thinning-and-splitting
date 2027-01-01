module

public import ChannelMass

@[expose] public section

/-!
# Averaging over all translations and cyclic shifts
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

open Pair

abbrev Randomizer (p : ℕ) := ZMod p × V p

def send (u : Randomizer p) := (translate u.2).trans (rot u.1)

lemma send_mem (u : Randomizer p) : send u ∈ D.group p := ⟨u.1,_,⟨u.2,rfl⟩,rfl⟩

lemma send_meas : Measurable (fun q : X p × Randomizer p => send q.2 q.1) := by
  let A := fun k => {q : X p × Randomizer p | q.2.1 = k}
  let f := fun k (q : X p × Randomizer p) => rot k (translate q.2.2 q.1)
  have v : UniqueCell A := fun _ _ _ x y => Eq.trans (Eq.symm x) y
  have m (k) : Measurable (f k) := (rot k).measurable.comp
    ((Coordinates.point_meas J).comp (((Coordinates.label_meas J).comp measurable_fst).prodMk
      (((Coordinates.value_meas J).comp measurable_fst).add (measurable_snd.comp measurable_snd))))
  let x := point (p := p) none 0
  have e : (fun q : X p × Randomizer p => send q.2 q.1) = patch A f x := funext fun q =>
    (patch_on v f x (show q ∈ A q.2.1 from rfl)).symm
  rw [e]
  exact patch_meas v (fun _ => measurableSet_eq_fun (measurable_fst.comp measurable_snd)
    measurable_const) m _

def fixedShift (k : ZMod p) := (Coordinates.product (ZMod p)).map (Prod.mk k)

instance shift_prob (k : ZMod p) : IsProbabilityMeasure (fixedShift k) :=
  (Measure.isProbabilityMeasure_map_iff measurable_prodMk_left.aemeasurable).mpr inferInstance

def randomLaw (p : ℕ) [Fact p.Prime] :=
  Label.mix (fun _ : ZMod p => (1:ℝ) / p) fixedShift

lemma uniform_shift : Label.Weights (fun _ : ZMod p => (1:ℝ) / p) := by
  have h := (Nat.cast_pos (α := ℝ)).mpr (Fact.out : p.Prime).pos
  refine ⟨fun _ => by positivity,?_⟩
  have t := hasSum_fintype (fun _ : ZMod p => (1:ℝ) / p)
  rw [Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,mul_div_cancel₀ _ h.ne'] at t
  exact t

instance random_prob : IsProbabilityMeasure (randomLaw p) := Label.mix_probability uniform_shift

lemma fixed_law (k : ZMod p) (x : X p) :
    MeasurePreserving (fun z : V p => send (k,z) x) (Coordinates.product (ZMod p))
      ((D.model p).comp (shift k (label x))) := by
  have h : MeasurePreserving (fun z : V p => value x + z) (Coordinates.product (ZMod p))
      (Coordinates.product (ZMod p)) :=
    measurePreserving_pi (fun _ => haar) (fun _ => haar)
      (f := fun i y => value x i + y) (fun _ => measurePreserving_add_left _ _)
  exact (rot_preserves k (label x)).comp ((Coordinates.point_preserving J _).comp h)

def mean (t : Bool) (B : Set (Cloud (X p))) :=
  if t then ((D.model p).comp none).real (single ⁻¹' B)
  else (1/(p:ℝ)) * ∑ i, ((D.model p).comp (some i)).real (single ⁻¹' B)

lemma mean_law {B : Set (Cloud (X p))} (m : MeasurableSet B) :
    pointProb (D.law p) 1 B = D.a * D.mean false B + D.c * D.mean true B := by
  rw [pointProb_one _ m,law,(D.model p).law_real (m.preimage measurable_single),Fintype.sum_option,
    add_comm]
  simp only [mean,Bool.false_eq_true,ite_false,ite_true]
  rw [← mul_assoc,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  change D.a / p * _ = _
  rw [mul_one_div]

lemma send_single_meas {B : Set (Cloud (X p))} (m : MeasurableSet B) (x : X p) :
    MeasurableSet {u : Randomizer p | single (send u x) ∈ B} :=
  by
    change MeasurableSet ((fun u : Randomizer p => single (send u x)) ⁻¹' B)
    apply MeasurableSet.preimage m
    change Measurable (single ∘ (fun u : Randomizer p => send u x))
    apply Measurable.comp measurable_single
    change Measurable ((fun q : X p × Randomizer p => send q.2 q.1) ∘ Prod.mk x)
    exact (send_meas (p := p)).comp measurable_prodMk_left

lemma send_mass {B : Set (Cloud (X p))} (m : MeasurableSet B) (x : X p) (i : ZMod p) :
    (fixedShift i).real {v | single (send v x) ∈ B} =
      ((D.model p).comp (shift i (label x))).real (single ⁻¹' B) := by
  rw [fixedShift,measureReal_def,Measure.map_apply measurable_prodMk_left (send_single_meas m x)]
  exact (D.fixed_law i x).measureReal_preimage (m.preimage measurable_single).nullMeasurableSet

lemma send_sum {B : Set (Cloud (X p))} (m : MeasurableSet B) (x : X p) :
    (randomLaw p).real {u | single (send u x) ∈ B} =
      (1 / (p:ℝ)) * ∑ i, ((D.model p).comp (shift i (label x))).real (single ⁻¹' B) := by
  rw [randomLaw,Label.mix_real uniform_shift (send_single_meas m x),tsum_fintype,← Finset.mul_sum]
  exact congrArg (fun y : ℝ => (1/(p:ℝ))*y) (Finset.sum_congr rfl fun i _ => D.send_mass m x i)

lemma random_point {B : Set (Cloud (X p))} (m : MeasurableSet B) (x : X p) {t : Bool}
    (hx : label x = none ↔ t = true) :
    (randomLaw p).real {u | single (send u x) ∈ B} = D.mean t B := by
  rw [D.send_sum m x]
  cases t with
  | true =>
    have h := hx.mpr rfl
    simp only [h,shift_none,Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,mean,ite_true]
    rw [← mul_assoc,div_mul_cancel₀ _ (Nat.cast_pos.mpr (Fact.out : p.Prime).pos).ne',one_mul]
  | false =>
    obtain ⟨i,hi⟩ := Option.ne_none_iff_exists'.mp (mt hx.mp (by decide))
    simp only [hi,shift_some,mean,Bool.false_eq_true,ite_false]
    exact congrArg (fun z : ℝ => (1/(p:ℝ))*z) (Equiv.sum_comp (Equiv.addRight i)
      (fun j => ((D.model p).comp (some j)).real (single ⁻¹' B)))

end Density
end EquivariantThinning.Tori.Late.Cycle
