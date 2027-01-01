module

public import SegmentStop

@[expose] public section

/-! # Positive arrow masses force a finite first cut -/
open MeasureTheory Set Filter Function
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry.Segment

variable {E : Type*} [MeasurableSpace E]


structure Colors (μ : Measure E) (L R : Set E) : Prop where
  left : MeasurableSet L
  right : MeasurableSet R
  disjoint : Disjoint L R
  pl : μ L ≠ 0
  pr : μ R ≠ 0

variable {μ : Measure E} {L R : Set E}

lemma Colors.swap (c : Colors μ L R) : Colors μ R L :=
  ⟨c.right,c.left,c.disjoint.symm,c.pr,c.pl⟩

variable [IsProbabilityMeasure μ]

def conditioned (μ : Measure E) [IsProbabilityMeasure μ] (L : Set E) :=
  (μ L)⁻¹ • (iid ℕ μ).restrict (start L)

lemma start_mass (l : MeasurableSet L) (μ : Measure E) [IsProbabilityMeasure μ] :
    iid ℕ μ (start L) = μ L := by
  change iid ℕ μ ((fun x => x 0) ⁻¹' L) = _
  rw [← Measure.map_apply (measurable_pi_apply _) l,Measure.infinitePi_map_eval]

lemma hit_mass (c : Colors μ L R) : iid ℕ μ (hit L R 0) = μ R * μ L := by
  change iid ℕ μ ((fun x => (x 0,x 1)) ⁻¹' (R ×ˢ L)) = _
  rw [← Measure.map_apply (by fun_prop) (c.right.prod c.left),
    Measure.infinitePi_map_eval_prod (show (0:ℕ) ≠ 1 by decide), Measure.prod_prod]

lemma missed_null (c : Colors μ L R) : iid ℕ μ (missed L R) = 0 := by
  let N := {y : Fin 2 → E | y 0 ∈ R ∧ y 1 ∈ L}
  have mn : MeasurableSet N := by
    have e (i : Fin 2) : Measurable (fun y : Fin 2 → E => y i) := measurable_pi_apply _
    exact (e 0 c.right).inter (e 1 c.left)
  have pos : finite μ 2 N ≠ 0 := by
    have h : iid ℕ μ (hit L R 0) = finite μ 2 N := by
      have k := product μ 2 mn (MeasurableSet.univ (α := ℕ → E))
      rw [Set.preimage_univ,Set.inter_univ,measure_univ,mul_one] at k
      exact k
    rw [← h,hit_mass c]
    exact mul_ne_zero c.pr c.pl
  have small : finite μ 2 Nᶜ < 1 :=
    lt_of_le_of_ne prob_le_one (fun h => pos ((prob_compl_eq_one_iff mn).mp h))
  have sub : missed L R ⊆ front 2 ⁻¹' Nᶜ ∩ drop 2 ⁻¹' missed L R := by
    intro x hx
    refine ⟨hx 0,?_⟩
    intro n hn
    apply hx (2+n)
    change x (2+n) ∈ R ∧ x (2+(n+1)) ∈ L at hn
    rw [← Nat.add_assoc] at hn
    exact hn
  have h := measure_mono (μ := iid ℕ μ) sub
  rw [product μ 2 mn.compl (missed_meas c.left c.right)] at h
  by_contra bad
  have e := ENNReal.mul_lt_mul_left bad (measure_ne_top _ _) small
  rw [one_mul] at e
  exact e.not_ge h

lemma conditioned_prob (c : Colors μ L R) : IsProbabilityMeasure (conditioned μ L) := by
  constructor
  rw [conditioned,smul_apply,smul_eq_mul,Measure.restrict_apply_univ,
    start_mass c.left,ENNReal.inv_mul_cancel c.pl (measure_ne_top _ _)]

lemma conditioned_apply {s : Set (ℕ → E)} (l : MeasurableSet L) (μ : Measure E)
    [IsProbabilityMeasure μ] :
    conditioned μ L s = (μ L)⁻¹ * iid ℕ μ (s ∩ start L) := by
  rw [conditioned,smul_apply,smul_eq_mul,Measure.restrict_apply' (start_meas l)]

end RenewalSymmetry.Segment
