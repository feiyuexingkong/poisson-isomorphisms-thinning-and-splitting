module

public import TripleOutput

@[expose] public section

/-! # Combining the two decisions and controlling their signed error -/
open MeasureTheory Set Filter Function IIDCloud PoissonGroups EquivariantThinning.Cube
open UniversalPoisson.Codes
noncomputable section
namespace FinitePoissonSplitting
namespace Pairs
open Roles Trial



variable {S : Type*} [MeasurableSpace S] {ν : Measure S} {E : Graph S}
    {p a b r : ℝ} {U : Set (Cloud S)}

lemma Range.mass (h : Range p) : p * rho p = 2*p-1 :=
  mul_div_cancel₀ _ h.pos.ne'

lemma Range.rest (h : Range p) : p * (1-rho p) = 1-p := by linarith [h.mass]

lemma Range.rho_nonneg (h : Range p) : 0 ≤ rho p := div_nonneg h.blo h.pos.le

lemma Range.rho_lt (h : Range p) : rho p < 1 :=
  (div_lt_one h.pos).mpr (by linarith [h.high])

def both [MeasurableEq S] (R : Outputs S 2) (T : Outputs S 3) : ∀ n, Outputs S n
  | 2 => R
  | 3 => T
  | n => trivialLayer S n

def residual (ν : Measure S) (E : Graph S) (p : ℝ) (U : Set (Cloud S)) :=
  marked ν E U - rho p * base ν U 2

variable [StandardBorelSpace S] [IsProbabilityMeasure ν] [NullSingletonClass ν]

namespace Choice
variable (D : Choice ν E (rho p) a b)
include D

lemma maps (h : Range p) :
    ∃ F G, Partitions F G ∧ (input ν p).map G = targetB ν p ∧
      ∀ U, MeasurableSet U →
        ((input ν p).map F).real U - (targetA ν p).real U =
          (p + (1-p)*b) * residual ν E p U := by
  obtain ⟨R,hR⟩ := pair_layer D.regular
  obtain ⟨T,hT⟩ := D.triple_layer
  let W := both R T
  let F := assemble (fun n => (W n).f)
  let G := assemble (fun n => (W n).g)
  have mf : Measurable F := (assemble_thinning (fun n => (W n).fr)).meas
  have mg : Measurable G := (assemble_thinning (fun n => (W n).gr)).meas
  have ef (n : ℕ) : F ∘ sample (n := n) = (W n).f :=
    funext (assemble_sample (fun i => (W i).fr))
  have eg (n : ℕ) : G ∘ sample (n := n) = (W n).g :=
    funext (assemble_sample (fun i => (W i).gr))
  have part (c : Cloud S) : Allocated c (F c) (G c) := by
    have s := (W c.card).part (enum (⟨c,rfl⟩ : Class S c.card))
    rw [enum_sample] at s
    exact s
  refine ⟨F,G,⟨mf,mg,fun c => Finset.disjoint_left.mpr fun y hy => (part c y).2 hy,
    fun c y => (part c y).1⟩,?_,?_⟩
  · have : IsProbabilityMeasure (targetB ν p) := blend_probability ν _ _ h.blo h.bhi
    refine input_eq h mg _ (fun U hu => ?_)
    have q2 : chanceOf ν G U 2 = (1-rho p)*base ν U 1 + rho p*base ν U 0 := by
      change (∫ x, hit U ((G ∘ sample) x) ∂iid ν 2) = _
      rw [eg]; exact (hR U hu).2
    have q3 : chanceOf ν G U 3 = base ν U 1 := by
      change (∫ x, hit U ((G ∘ sample) x) ∂iid ν 3) = _
      rw [eg]; exact (hT U hu).2
    rw [q2,q3,targetB,blend_real ν h.blo h.bhi hu,mul_add,← mul_assoc,← mul_assoc p (rho p),
      h.mass,h.rest]
    ring
  · intro U hu
    have q2 : chanceOf ν F U 2 = (1-rho p)*base ν U 1 + marked ν E U := by
      change (∫ x, hit U ((F ∘ sample) x) ∂iid ν 2) = _
      rw [ef]; exact (hR U hu).1
    have q3 : chanceOf ν F U 3 = a*base ν U 2 + b*marked ν E U := by
      change (∫ x, hit U ((F ∘ sample) x) ∂iid ν 3) = _
      rw [ef]; exact (hT U hu).1
    rw [input_real h mf hu,q2,q3,targetA,blend_real ν h.pos.le h.high.le hu,residual]
    linear_combination
      (base ν U 1 - base ν U 2) * h.rest +
      ((1-p)*base ν U 2) * D.mass

lemma toExact (h : Range p) (z : p + (1-p)*b = 0) : exactSplit ν p := by
  obtain ⟨F,G,H,hg,hf⟩ := D.maps h
  refine ⟨F,G,H,?_,hg⟩
  have := h.target_prob ν
  refine input_eq h H.left _ (fun U hu => ?_)
  have q := hf U hu
  rw [z,zero_mul,input_real h H.left hu] at q
  exact sub_eq_zero.mp q

end Choice

lemma residual_size (reg : Regular ν E (rho p)) (i : ℕ) :
    residual ν E p (sizeSet S i) = 0 := by
  have h : marked ν E (sizeSet S i) =
      (∫ z, E.paired z * (if 2 = i then 1 else 0) ∂iid ν 2) := by
    apply integral_congr_ae
    filter_upwards [ae_injective ν 2] with z hz
    by_cases e : 2 = i <;> simp [score,sizeSet,hit,Set.indicator,card_sample hz,e]
  rw [residual,h,integral_mul_const,base_size]
  exact sub_eq_zero.mpr (congrArg (· * (if 2 = i then 1 else 0)) reg.density)

omit [NullSingletonClass ν] in
lemma residual_bound (h : Range p) (reg : Regular ν E (rho p)) (hu : MeasurableSet U) :
    |residual ν E p U| ≤ rho p * (1-rho p) := by
  let f : Tuple S 2 → ℝ := score U
  let g (z : Tuple S 2) := E.paired z * f z
  have it : Integrable f (iid ν 2) :=
    EquivariantThinning.Boxes.int_bdd (score_meas hu) (score_bound U)
  have jt : Integrable g (iid ν 2) := E.pair_it.mul_bdd
    (score_meas hu).aestronglyMeasurable (ae_of_all _ (score_bound U))
  have mf (z) : 0 ≤ f z ∧ f z ≤ 1 := hit_bounds _ _
  have mg (z) : 0 ≤ E.paired z ∧ E.paired z ≤ 1 := E.b _ _
  have v (z) : 0 ≤ g z ∧ g z ≤ f z ∧ g z ≤ E.paired z :=
    ⟨mul_nonneg (mg z).1 (mf z).1,mul_le_of_le_one_left (mf z).1 (mg z).2,
      mul_le_of_le_one_right (mg z).1 (mf z).2⟩
  let M := marked ν E U
  let B := base ν U 2
  have m0 : 0 ≤ M := integral_nonneg fun _ => (v _).1
  have m1 : M ≤ rho p :=
    (integral_mono jt E.pair_it (fun z => (v z).2.2)).trans_eq reg.density
  have m2 : M ≤ B := integral_mono jt it (fun z => (v z).2.1)
  have m3 : B-M ≤ 1-rho p := by
    have e : (∫ z, f z - g z ∂iid ν 2) ≤ (∫ z, 1 - E.paired z ∂iid ν 2) := by
      refine integral_mono (it.sub jt) ((integrable_const _).sub E.pair_it) (fun z => ?_)
      change f z - E.paired z * f z ≤ 1 - E.paired z
      nlinarith [(mf z).2,(mg z).2]
    rw [integral_sub it jt,integral_sub (integrable_const _) E.pair_it,
      integral_const,probReal_univ,one_smul] at e
    exact e.trans_eq (congrArg (1 - ·) reg.density)
  change |M-rho p*B| ≤ _
  rw [abs_le]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left m3 h.rho_nonneg,
      mul_nonneg (sub_nonneg.mpr h.rho_lt.le) m0]
  · nlinarith [mul_le_mul_of_nonneg_left m1 (sub_nonneg.mpr h.rho_lt.le),
      mul_le_mul_of_nonneg_left m2 h.rho_nonneg]


lemma Choice.toSharp (D : Choice ν E (rho p) a (-2)) (h : Range p) (hp : 2/3 < p) :
    ∃ F G, CountSplit ν p F G ∧ (input ν p).map G = targetB ν p ∧
      tv ((input ν p).map F) (targetA ν p) = loss p := by
  obtain ⟨F,G,H,hg,hf⟩ := D.maps h
  have c : CountSplit ν p F G := by
    refine ⟨H,fun i => sub_eq_zero.mp ?_,fun _ => by rw [hg]⟩
    rw [hf _ (size_meas S i),residual_size D.regular,mul_zero]
  refine ⟨F,G,c,hg,le_antisymm (tv_le ?_) (tv_lower h c)⟩
  intro U hu
  have pos : 0 ≤ p + (1-p)*(-2) := by linarith
  rw [hf U hu,abs_mul,abs_of_nonneg pos]
  refine (mul_le_mul_of_nonneg_left (residual_bound h D.regular hu) pos).trans_eq ?_
  unfold loss
  linear_combination -rho p * h.mass

end Pairs
end FinitePoissonSplitting
