module

public import PureRows

@[expose] public section

/-!
# All ordinary pure inputs can contribute one circle point, with a controlled total mass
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

open Necessity
variable {a : ℝ}

lemma pure_ae (p : ℕ) [Fact p.Prime] (n : ℕ) :
    ∀ᵐ x ∂iid (D.law p) n, sample x ∈ D.ordinary p →
      (D.pureChoice p (sample x)).card = 1 := by
  let active (x : Fin n → X p) := valid ((D.model p).labels x)
  have q : ∀ᵐ x ∂iid (D.law p) n, ∀ z w, active x z → active x w →
      z ≠ w → D.priority x z ≠ D.priority x w := by
    refine ae_all_iff.mpr fun z => ae_all_iff.mpr fun w => ?_
    by_cases e : z = w
    · exact Eventually.of_forall fun _ _ _ t => (t e).elim
    filter_upwards [D.priority_ae (p := p) z w e] with x hx
    exact fun a b _ => hx a b
  filter_upwards [ae_injective (D.law p) n,q] with x hx r
  intro b
  have _ : Nonempty (Subtype (active x)) := nonempty_subtype.mpr (D.valid_exists hx b)
  obtain ⟨z,t⟩ := Finite.exists_min fun z : Subtype (active x) => D.priority x z.val
  have w : x ∈ D.wins z.val :=
    ⟨hx,z.property,fun u h e => lt_of_le_of_ne (t ⟨u,h⟩) (r z.val u z.property h (Ne.symm e))⟩
  rw [pureChoice,assemble_sample (D.pureRow_ok p),pureRow,patch_on D.wins_unique _ _ w]
  exact Pair.card_single _

abbrev input (p : ℕ) [Fact p.Prime] (a : ℝ) := process (D.law p) (pois a)

lemma prob (p : ℕ) [Fact p.Prime] (h : 0 ≤ a) : IsProbabilityMeasure (D.input p a) :=
  process_probability _ (pois_law h)

lemma ordinary_single (p : ℕ) [Fact p.Prime] (a : ℝ) :
    ∀ᵐ C ∂D.input p a, C ∈ D.ordinary p → (D.pureChoice p C).card = 1 := by
  have m : MeasurableSet {C | C ∈ D.ordinary p → (D.pureChoice p C).card = 1} := by
    simp only [imp_iff_not_or]
    exact (D.ordinary_meas p).compl.union (measurableSet_eq_fun
      (measurable_card.comp (D.pureChoice_ok p).meas) measurable_const)
  refine Measure.ae_sum_iff.mpr fun n => Measure.ae_smul_measure ?_ _
  exact (ae_map_iff measurable_sample.aemeasurable m).mpr (D.pure_ae p n)

lemma pure_bound (p : ℕ) [Fact p.Prime] (h : 0 ≤ a) :
    (D.input p a).real (D.pure p) ≤ D.a^2 * many a := by
  let B := {x : X p | label x = none}
  have e : (D.law p).real Bᶜ = D.a := by
    change (D.model p).law.real {x | (D.model p).label x = none}ᶜ = _
    rw [measureReal_compl ((D.model p).fibre none),probReal_univ,(D.model p).fibre_mass]
    exact sub_sub_cancel _ _
  refine hasSum_le ?_ (process_sum _ (pois_law h) (D.pure_meas _))
    ((sum_highMass (pois_law h)).mul_left _)
  intro n
  have u := (pois_law h).nonneg n
  by_cases q : 2 ≤ n
  · have v := point_mono (ν := D.law p) (n := n) D.pure_avoid
    rw [point_avoid,e] at v
    rw [highMass,ite_eq_left q,mul_comm (D.a^2)]
    exact mul_le_mul_of_nonneg_left (v.trans (pow_le_pow_of_le_one D.lo.le D.hi.le q)) u
  have z : pointProb (D.law p) n (D.pure p) = 0 := by
    apply point_zero
    filter_upwards [ae_injective (D.law p) n] with x hx
    exact fun r => q (r.1.trans_eq (card_sample hx))
  rw [z,highMass,ite_eq_right q,mul_zero,mul_zero]

def ordinaryMass (p : ℕ) [Fact p.Prime] (a : ℝ) := (D.input p a).real (D.ordinary p)

theorem ordinary_bound (p : ℕ) [Fact p.Prime] (h : 0 ≤ a) :
    D.ordinaryMass p a + D.r p * pois a p ≤ D.a^2 * many a := by
  have _ := D.prob p h
  rw [ordinaryMass,ordinary,measureReal_sdiff D.E_pure (D.E_meas _),← D.E_prob _ h,sub_add_cancel]
  exact D.pure_bound _ h

end Density
end EquivariantThinning.Tori.Late.Cycle
