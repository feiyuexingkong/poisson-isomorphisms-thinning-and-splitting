module

public import BinaryLaw
public import PricePost

@[expose] public section

/-!
# Pair rules as deterministic equivariant thinnings

The pair problem has exactly the same label symmetry as the original
problem. A rule on the two-point class extends measurably by deleting
the other classes. Restriction and extension are explicit.
-/
open MeasureTheory Set Filter IIDCloud
noncomputable section
namespace EquivariantThinning
namespace TV
open Counts Pair

variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
variable {ν : Measure S} [IsProbabilityMeasure ν] {G : Set (S ≃ᵐ S)}
variable {f : LabelRule S 2} {t d : ℝ} {B : Set (Cloud S)} {p : Counts.Seq}

def PairOutput (G : Set (S ≃ᵐ S)) (f : LabelRule S 2) : Prop :=
  Row G f ∧ ∀ x, (f x).card ≤ 1

def pairLoss (ν : Measure S) (t : ℝ) (f : LabelRule S 2) :=
  dist ((iid ν 2).map f) (process ν (binary t))

def pairBest (ν : Measure S) (G : Set (S ≃ᵐ S)) (t : ℝ) :=
  sInf {d : ℝ | ∃ f, PairOutput G f ∧ pairLoss ν t f = d}

omit [StandardBorelSpace S] [IsProbabilityMeasure ν] in
lemma pairBest_le (h : PairOutput G f) : pairBest ν G t ≤ pairLoss ν t f := by
  refine csInf_le ⟨0,?_⟩ ⟨f,h,rfl⟩
  rintro _ ⟨_,_,rfl⟩
  exact dist_nonneg

omit [StandardBorelSpace S] [IsProbabilityMeasure ν] in
lemma le_pairBest (h : ∀ f, PairOutput G f → d ≤ pairLoss ν t f) :
    d ≤ pairBest ν G t := by
  have z : PairOutput G (fun _ => ∅) := ⟨Row.erase,fun _ => by simp⟩
  refine le_csInf ⟨_,_,z,rfl⟩ ?_
  rintro _ ⟨f,hf,rfl⟩
  exact h f hf

omit [StandardBorelSpace S] [IsProbabilityMeasure ν] in
lemma pairBest_nonneg : 0 ≤ pairBest ν G t :=
  le_pairBest fun _ _ => dist_nonneg

omit [StandardBorelSpace S] in
lemma pair_probability (ν : Measure S) [IsProbabilityMeasure ν] (hf : PairOutput G f) :
    IsProbabilityMeasure ((iid ν 2).map f) :=
  (Measure.isProbabilityMeasure_map_iff hf.1.meas.aemeasurable).mpr inferInstance

lemma pair_test (hf : PairOutput G f) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (m : MeasurableSet B) : |mass ν f B - (process ν (binary t)).real B| ≤ pairLoss ν t f := by
  have a := pair_probability ν hf
  have b := process_probability ν (binary_law ht ht')
  have h := abs_le_dist (μ := (iid ν 2).map f) (ν := process ν (binary t)) m
  rw [measureReal_def,Measure.map_apply hf.1.meas m] at h
  exact h

lemma pairLoss_le (hf : PairOutput G f) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (h : ∀ B, MeasurableSet B → (∅ : Cloud S) ∉ B →
      |mass ν f B - t * pointProb ν 1 B| ≤ d) : pairLoss ν t f ≤ d := by
  have a := pair_probability ν hf
  have b := process_probability ν (binary_law ht ht')
  refine dist_noempty ∅ fun A m no => ?_
  rw [binary_prob ν ht ht' m,point_empty ν no,mul_zero,zero_add,
    measureReal_def,Measure.map_apply hf.1.meas m]
  exact h _ m no

theorem pairBest_le_one (ν : Measure S) [IsProbabilityMeasure ν] (G : Set (S ≃ᵐ S))
    (ht : 0 ≤ t) (ht' : t ≤ 1) : pairBest ν G t ≤ 1 := by
  have z : PairOutput G (fun _ => ∅) := ⟨Row.erase,fun _ => by simp⟩
  refine (pairBest_le z).trans (pairLoss_le z ht ht' ?_)
  intro B _ no
  have e : mass ν (fun _ : Fin 2 → S => ∅) B = 0 := (pointProb_zero ν B).symm.trans (point_empty ν no)
  have a : 0 ≤ pointProb ν 1 B := measureReal_nonneg
  rw [e,zero_sub,abs_neg,abs_of_nonneg (mul_nonneg ht a)]
  exact (mul_le_of_le_one_left a ht').trans measureReal_le_one

def pairRows (f : LabelRule S 2) : ∀ n, LabelRule S n
  | 0 => fun _ => ∅
  | 1 => fun _ => ∅
  | 2 => f
  | _+3 => fun _ => ∅

omit [StandardBorelSpace S] in
lemma pairRows_ok (hf : Row G f) : ∀ n, Row G (pairRows f n) := by
  rintro (_|(_|(_|k)))
  · exact Row.erase
  · exact Row.erase
  · exact hf
  · exact Row.erase

lemma embedded_mass (hp : Law p) (hf : Row G f) (m : MeasurableSet B)
    (no : (∅ : Cloud S) ∉ B) :
    (process ν p).real (assemble (pairRows f) ⁻¹' B) = p 2 * mass ν f B := by
  have h := pairRows_ok hf
  have a := process_sum ν hp (m.preimage (assemble_thinning h).meas)
  refine a.unique ?_
  refine (hasSum_ite_eq 2 (p 2 * mass ν f B)).congr_fun ?_
  intro n
  have eq : sample (n := n) ⁻¹' (assemble (pairRows f) ⁻¹' B) = pairRows f n ⁻¹' B := by
    ext x
    simp only [mem_preimage,assemble_sample h]
  rw [pointProb,eq]
  rcases n with _|(_|(_|k))
  · simp [pairRows,no,Measure.real]
  · simp [pairRows,no,Measure.real]
  · simp [pairRows,mass]
  · have a : k+3 ≠ 2 := by omega
    simp [pairRows,no,Measure.real,a]

lemma output_bound (ν : Measure S) [IsProbabilityMeasure ν] (hf : Row G f) :
    mass ν f {c | c.card = 1} ≤ 1 - tau ν G := by
  have h := pairRows_ok hf
  have a := singleton_upper ν (assemble_thinning h)
  have eq : sample (n := 2) ⁻¹' (assemble (pairRows f) ⁻¹' {c | c.card = 1}) =
      f ⁻¹' {c | c.card = 1} := by
    ext x
    simp only [mem_preimage,assemble_sample h,pairRows]
  rw [pointProb,eq] at a
  exact a

theorem pair_obstruction (ν : Measure S) [IsProbabilityMeasure ν]
    (G : Set (S ≃ᵐ S)) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    max (t - 1 + tau ν G) 0 ≤ pairBest ν G t := by
  refine max_le (le_pairBest fun f hf => ?_) pairBest_nonneg
  have m : MeasurableSet {c : Cloud S | c.card = 1} :=
    measurableSet_eq_fun measurable_card measurable_const
  have a := pair_test (ν := ν) hf ht ht' m
  have e : (single ⁻¹' {c : Cloud S | c.card = 1}) = univ := by ext; simp
  rw [binary_noempty ν ht ht' m (by simp),e,show ν.real univ = 1 by simp [Measure.real],
    mul_one,abs_le] at a
  linarith only [a.1,output_bound ν hf.1]

lemma pick_limited {C : Set (S × S)} (h : Admissible G C) :
    PairOutput G (select C) := by
  refine ⟨pick_row h,fun x => ?_⟩
  unfold Pair.select Function.comp Pair.pick
  split
  · simp
  split <;> simp

theorem pair_profile (hG : ∀ g ∈ G, MeasurePreserving g ν ν) (hd : PairStatistic ν G)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    pairBest ν G t = max (t - 1 + tau ν G) 0 := by
  refine le_antisymm ?_ (pair_obstruction ν G ht ht')
  let r := min t (1 - tau ν G)
  have lo : 0 ≤ r := le_min ht (sub_nonneg.mpr (tau_unit ν G).2)
  have hi : r ≤ t := min_le_left _ _
  obtain ⟨C,hc,law⟩ := pair_winner hG hd lo (min_le_right _ _)
  have hf := pick_limited hc
  refine (pairBest_le hf).trans (pairLoss_le hf ht ht' ?_)
  intro B m no
  have e : t - r ≤ max (t - 1 + tau ν G) 0 := by
    unfold r
    rcases le_total t (1-tau ν G) with h|h
    · rw [min_eq_left h,sub_self]
      exact le_max_right _ _
    · rw [min_eq_right h,show t - (1 - tau ν G) = t - 1 + tau ν G by ring]
      exact le_max_left _ _
  have n : 0 ≤ pointProb ν 1 B := measureReal_nonneg
  rw [mass,pick_law hc law m,point_empty ν no,mul_zero,zero_add,abs_sub_comm,← sub_mul,
    abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hi) n)]
  exact (mul_le_of_le_one_right (sub_nonneg.mpr hi) measureReal_le_one).trans e

end TV
end EquivariantThinning
